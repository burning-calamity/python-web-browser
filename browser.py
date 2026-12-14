"""HTML Copy Browser 4.0 — native desktop application.
Install: python -m pip install PySide6
Run:     python html_browser_dark.py
Test:    python html_browser_dark.py --self-test (no Qt required)
"""
from __future__ import annotations

import codecs
import csv
import json
import zipfile
from datetime import datetime, timezone
import gzip
import io
import ipaddress
import tempfile
import queue
import re
import secrets
import sys
import threading
import time
import unittest
import zlib
from collections import OrderedDict
from dataclasses import dataclass, replace
from html import escape, unescape
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.error import HTTPError
from urllib.parse import parse_qs, quote, urlencode, urljoin, urlsplit, urlunsplit, urldefrag
from urllib.request import HTTPRedirectHandler, Request, build_opener

MAX_BYTES = 12 * 1024 * 1024
MAX_ARCHIVE_META = 64 * 1024
MAX_TEXT_CHARS = 2_000_000
TIMEOUT = 15
MAX_LINKS = 10000


def normalize_url(value):
    value = value.strip()
    if not value:
        raise ValueError('Enter a website address.')
    if any(ord(c) < 32 or ord(c) == 127 for c in value) or '\\' in value:
        raise ValueError('Invalid characters in address.')
    if value.startswith('//'):
        value = 'https:' + value
    elif re.match(r'^(?:[^/:?#]+|\[[^\]]+\]):\d+(?:[/?#]|$)', value):
        value = 'https://' + value
    elif not re.match(r'^[a-z][a-z0-9+.-]*:', value, re.I):
        value = 'https://' + value
    p = urlsplit(value)
    if p.scheme.lower() not in ('http', 'https') or not p.hostname:
        raise ValueError('Only HTTP and HTTPS website addresses are supported.')
    if p.username is not None or p.password is not None:
        raise ValueError('Addresses containing credentials are not supported.')
    port = p.port
    host = p.hostname.encode('idna').decode('ascii')
    if ':' in host:
        host = '[' + str(ipaddress.IPv6Address(host)) + ']'
    elif not re.fullmatch(r'[a-zA-Z0-9._-]+', host) or not host.strip('.'):
        raise ValueError('Invalid hostname.')
    if port == 0:
        raise ValueError('Invalid port.')
    netloc = host + (':' + str(port) if port is not None else '')
    return urlunsplit((p.scheme.lower(), netloc,
                       quote(p.path or '/', safe="/%:@!$&'()*+,;=-._~"),
                       quote(p.query, safe="%/?@:!$&'()*+,;=-._~"),
                       quote(p.fragment, safe="%/?@:!$&'()*+,;=-._~")))


def resolve(base, value):
    if not value or not value.strip():
        return None
    try:
        return normalize_url(urljoin(base, value.strip()))
    except (ValueError, UnicodeError):
        return None


class SafeRedirect(HTTPRedirectHandler):
    max_redirections = 8
    max_repeats = 3

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return super().redirect_request(req, fp, code, msg, headers, normalize_url(newurl))


def decode_html(data, charset=None):
    if data.startswith(codecs.BOM_UTF8):
        return data.decode('utf-8-sig', errors='replace')
    if data.startswith((codecs.BOM_UTF32_LE, codecs.BOM_UTF32_BE)):
        return data.decode('utf-32', errors='replace')
    if data.startswith((codecs.BOM_UTF16_LE, codecs.BOM_UTF16_BE)):
        return data.decode('utf-16', errors='replace')
    meta = re.search(rb'<meta\b[^>]*charset\s*=\s*["\']?\s*([a-zA-Z0-9_\-]+)', data[:8192], re.I)
    for encoding in (charset, meta.group(1).decode('ascii') if meta else None, 'utf-8', 'windows-1252'):
        if encoding:
            try:
                return data.decode(encoding)
            except (LookupError, UnicodeError):
                pass
    return data.decode('utf-8', errors='replace')


def decompress(data, encoding):
    encodings = [x.strip().lower() for x in encoding.split(',') if x.strip()]
    if len(encodings) > 4:
        raise ValueError('Too many content encodings.')
    for layer in reversed(encodings):
        data = _decompress_layer(data, layer)
    return _decompress_layer(data, 'identity')


def _decompress_layer(data, encoding):
    if encoding in ('identity', ''):
        result = data
    elif encoding in ('gzip', 'x-gzip'):
        with gzip.GzipFile(fileobj=io.BytesIO(data)) as stream:
            result = stream.read(MAX_BYTES + 1)
    elif encoding == 'deflate':
        for mode in (zlib.MAX_WBITS, -zlib.MAX_WBITS):
            try:
                obj = zlib.decompressobj(mode)
                result = obj.decompress(data, MAX_BYTES + 1)
                if len(result) <= MAX_BYTES and (not obj.eof or obj.unused_data):
                    raise ValueError('Incomplete or invalid deflate response.')
                break
            except zlib.error:
                if mode < 0:
                    raise
    else:
        raise ValueError('Unsupported content encoding: ' + encoding)
    if len(result) > MAX_BYTES:
        raise ValueError('Page exceeds the 12 MB decompressed HTML limit.')
    return result


@dataclass(frozen=True)
class Page:
    url: str
    status: int
    raw: bytes
    source: str
    mime: str
    elapsed: float
    charset: str | None = None
    headers: tuple = ()


class Cancelled(Exception):
    pass


def check_cancel(event):
    if event is not None and event.is_set():
        raise Cancelled("Request cancelled.")


def fetch_page(url, cancel=None, progress=None):
    check_cancel(cancel)
    url = normalize_url(url)
    requested, fragment = urldefrag(url)
    start = time.monotonic()
    request = Request(requested, headers={
        'User-Agent': 'HTMLCopyBrowser/4.0 (read-only HTML viewer)',
        'Accept': 'text/html,application/xhtml+xml,text/plain;q=0.8',
        'Accept-Encoding': 'gzip, deflate',
    })
    try:
        response = build_opener(SafeRedirect()).open(request, timeout=TIMEOUT)
    except HTTPError as exc:
        if 300 <= exc.code < 400:
            exc.close()
            raise
        response = exc
    with response:
        mime = response.headers.get_content_type()
        if mime not in ('text/html', 'application/xhtml+xml', 'text/plain'):
            raise ValueError(f'HTTP {response.getcode()}: unsupported response type: {mime}')
        declared = response.headers.get('Content-Length', '')
        if declared.isdigit() and int(declared) > MAX_BYTES:
            raise ValueError('Response exceeds the 12 MB download limit.')
        chunks, size = bytearray(), 0
        while True:
            check_cancel(cancel)
            reader = getattr(response, "read1", response.read)
            chunk = reader(min(65536, MAX_BYTES + 1 - size))
            if time.monotonic() - start > 45:
                raise TimeoutError('Page download took too long.')
            if not chunk:
                break
            size += len(chunk)
            if size > MAX_BYTES:
                raise ValueError('Response exceeds the 12 MB download limit.')
            chunks.extend(chunk)
            if progress:
                progress(size, int(declared) if declared.isdigit() else 0)
        check_cancel(cancel)
        if declared.isdigit() and size != int(declared):
            raise ValueError('Incomplete HTTP response: received fewer bytes than declared.')
        raw = decompress(bytes(chunks), response.headers.get('Content-Encoding', 'identity'))
        final = normalize_url(response.geturl())
        if fragment and not urlsplit(final).fragment:
            final += '#' + fragment
        charset = response.headers.get_content_charset()
        # Avoid retaining cookies or authentication-related headers in snapshots.
        allowed_headers = {'content-type', 'content-length', 'content-encoding', 'last-modified', 'etag', 'cache-control', 'date', 'server'}
        headers = tuple((k, v) for k, v in response.headers.items() if k.lower() in allowed_headers)
        return Page(final, response.getcode(), raw, decode_html(raw, charset),
                    mime, time.monotonic() - start, charset, headers)


class BaseFinder(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.href = None
        self.skip = []

    def handle_starttag(self, tag, attrs):
        if tag in DROP_CONTENT and tag not in VOID:
            self.skip.append(tag)
        elif not self.skip and tag == 'base' and self.href is None:
            self.href = first_attrs(attrs).get('href')

    def handle_endtag(self, tag):
        if tag in self.skip:
            while self.skip.pop() != tag:
                pass

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)
        if tag not in VOID:
            self.handle_endtag(tag)


def first_attrs(attrs):
    result = {}
    for key, value in attrs:
        result.setdefault(key, value)
    return result


DROP_CONTENT = set('script iframe object embed applet template svg math noscript textarea select button video audio canvas xmp plaintext noembed noframes'.split())
VOID = set('area base br col embed hr img input link meta param source track wbr'.split())
ALLOWED = set(('html head body title style link a abbr address article aside b bdi bdo blockquote br caption cite code col colgroup data dd del details dfn div dl dt em figcaption figure footer h1 h2 h3 h4 h5 h6 header hgroup hr i img ins kbd li main mark menu nav ol p picture pre q rp rt ruby s samp section small source span strong sub summary sup table tbody td th thead time tr tfoot u ul var wbr').split())
COMMON_ATTRS = set('id class style title lang dir role hidden width height align valign colspan rowspan scope start reversed type value open datetime alt loading decoding media sizes border cellpadding cellspacing bgcolor color face size'.split())


class PreviewParser(HTMLParser):
    def __init__(self, base, origin, assets):
        super().__init__(convert_charrefs=False)
        self.base = base
        self.origin = origin
        self.assets = assets
        self.parts = []
        self.skip = []
        self.links = OrderedDict()
        self.anchor = None
        self.anchor_label = ''
        self.in_style = False
        self.in_title = False
        self.title = ''
        self.text_parts = []
        self.text_size = 0

    def handle_starttag(self, tag, attrs):
        if self.skip:
            if tag in DROP_CONTENT and tag not in VOID:
                self.skip.append(tag)
            return
        if tag in DROP_CONTENT:
            if tag not in VOID:
                self.skip.append(tag)
            return
        if tag not in ALLOWED:
            return
        a = first_attrs(attrs)
        clean = {k: v for k, v in a.items() if v is not None and (k in COMMON_ATTRS or re.fullmatch(r'aria-[a-z][a-z0-9-]*', k))}
        if tag in {'p','div','br','li','h1','h2','h3','h4','h5','h6','tr','section','article','hr','blockquote'}:
            self.add_text('\n')
        if tag == 'a':
            target = resolve(self.base, a.get('href'))
            self.finish_anchor()
            if target:
                clean['href'] = self.origin + '/go?' + urlencode({'url': target}) if self.origin else target
                clean['rel'] = 'noreferrer'
                if target in self.links or len(self.links) < MAX_LINKS:
                    self.links.setdefault(target, '')
                    self.anchor = target
            if a.get('name'):
                clean['name'] = a['name']
        elif tag == 'link':
            if not self.assets or 'stylesheet' not in (a.get('rel') or '').lower().split():
                return
            target = resolve(self.base, a.get('href'))
            if not target:
                return
            clean.update(rel='stylesheet', href=target, referrerpolicy='no-referrer')
        elif tag in ('img', 'source'):
            if tag == 'img' and a.get('alt'):
                self.record_text(a['alt'])
            if not self.assets:
                if tag == 'img' and a.get('alt'):
                    self.parts.append(escape('[Image: ' + a['alt'] + ']'))
                return
            target = resolve(self.base, a.get('src')) or resolve(self.base, a.get('data-src')) or resolve(self.base, a.get('data-original'))
            # Preserve common responsive image candidates (skip data URLs).
            srcset = []
            candidates = a.get('srcset') or a.get('data-srcset') or ''
            for candidate in ([] if 'data:' in candidates.lower() else candidates.split(',')[:100]):
                fields = candidate.strip().split()
                if not fields or len(fields) > 2:
                    continue
                link = resolve(self.base, fields[0])
                if link and (len(fields) == 1 or re.fullmatch(r'(?:\d+w|\d+(?:\.\d+)?x)', fields[1])):
                    srcset.append(' '.join([link] + fields[1:]))
            if srcset:
                clean['srcset'] = ', '.join(srcset)
            if tag == 'source' and a.get('type'):
                clean['type'] = a['type']
            if target:
                clean['src'] = target
            clean['referrerpolicy'] = 'no-referrer'
        elif tag == 'style':
            self.in_style = True
        elif tag == 'title':
            self.in_title = True
        attrs_out = ''.join(' ' + k + '="' + escape(v, quote=True) + '"' for k, v in clean.items())
        self.parts.append('<' + tag + attrs_out + '>')

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)
        if tag not in VOID:
            self.handle_endtag(tag)

    def handle_endtag(self, tag):
        if self.skip:
            if tag in self.skip:
                while self.skip.pop() != tag:
                    pass
            return
        if tag in {'p','div','li','h1','h2','h3','h4','h5','h6','tr','section','article','blockquote'}:
            self.add_text('\n')
        if tag == 'a':
            self.finish_anchor()
        if tag == 'style':
            self.in_style = False
        if tag == 'title':
            self.in_title = False
        if tag in ALLOWED and tag not in VOID:
            self.parts.append('</' + tag + '>')

    def add_text(self, text):
        if self.text_size < MAX_TEXT_CHARS:
            text = text[:MAX_TEXT_CHARS - self.text_size]
            self.text_parts.append(text)
            self.text_size += len(text)

    def finish_anchor(self):
        if self.anchor and not self.links[self.anchor].strip():
            self.links[self.anchor] = self.anchor_label
        self.anchor = None
        self.anchor_label = ''

    def record_text(self, text):
        if not self.in_style and not self.in_title:
            self.add_text(text)
        if self.anchor:
            self.anchor_label += text[:max(0, 250 - len(self.anchor_label))]
        if self.in_title:
            self.title += text[:max(0, 300 - len(self.title))]

    def handle_data(self, data):
        if not self.skip:
            self.parts.append(data if self.in_style else escape(data, quote=False))
            self.record_text(data)

    def handle_entityref(self, name):
        if not self.skip:
            text = '&' + name + ';'
            self.parts.append(text)
            self.record_text(unescape(text))

    def handle_charref(self, name):
        if not self.skip:
            text = '&#' + name + ';'
            self.parts.append(text)
            self.record_text(unescape(text))


@dataclass(frozen=True)
class Preview:
    html: str
    links: tuple
    title: str
    text: str = ""


def make_preview(page, origin, assets):
    start = '<!doctype html><meta charset="utf-8">'
    if not origin:
        # Standalone export: no scripts, forms, or network assets. Links open original sites.
        policy = "default-src 'none'; style-src 'unsafe-inline'; form-action 'none'; base-uri 'none'"
        start += '<meta http-equiv="Content-Security-Policy" content="' + escape(policy, quote=True) + '">'
        assets = False
    if page.mime == 'text/plain':
        return Preview(start + '<pre style="white-space:pre-wrap">' + escape(page.source) + '</pre>', (), '', page.source[:MAX_TEXT_CHARS])
    finder = BaseFinder()
    finder.feed(page.source)
    finder.close()
    base = resolve(page.url, finder.href) or page.url
    parser = PreviewParser(base, origin, assets)
    parser.feed(page.source)
    parser.close()
    parser.finish_anchor()
    if assets:
        start += '<base href="' + escape(base, quote=True) + '">'
    links = tuple((target, ' '.join(label.split()) or target) for target, label in parser.links.items())
    text = '\n'.join(line for line in (' '.join(x.split()) for x in ''.join(parser.text_parts).splitlines()) if line)
    return Preview(start + ''.join(parser.parts), links, ' '.join(parser.title.split()), text)


# A CSS-only reading theme: no scripts or extra network requests. The original
# source and saved files are deliberately unchanged.
DARK_PREVIEW_STYLE = """<style id="html-copy-reader-theme">
:root { color-scheme: dark !important; background: #161a21 !important; }
html, body { background-color: #161a21 !important; color: #e4e9f1 !important; }
body :is(main, article, section, aside, header, footer, nav, div, p, ul, ol, li,
          table, thead, tbody, tr, td, th, blockquote, details, summary, figure,
          figcaption, h1, h2, h3, h4, h5, h6, span, label, dl, dt, dd) {
  background-color: transparent !important; color: #e4e9f1 !important;
  border-color: #465166 !important;
}
body :is(pre, code, kbd, samp) { background-color: #252c38 !important; color: #e4e9f1 !important; }
body a, body a * { color: #91c6ff !important; text-decoration-color: #91c6ff !important; }
body a:visited, body a:visited * { color: #c4a8f4 !important; }
body mark { background-color: #725b24 !important; color: #fff3c9 !important; }
body hr { border-color: #465166 !important; }
</style>"""


def themed_preview(html, dark=False):
    if not dark:
        return html
    # make_preview always creates this trusted prefix (including text pages).
    prefix = '<!doctype html><meta charset="utf-8">'
    if html.startswith(prefix):
        return prefix + DARK_PREVIEW_STYLE + html[len(prefix):]
    raise ValueError('Unexpected preview document format.')


def read_local_html(path, base_url):
    path = Path(path)
    with path.open('rb') as stream:
        raw = stream.read(MAX_BYTES + 1)
    if len(raw) > MAX_BYTES:
        raise ValueError('HTML file exceeds the 12 MB limit.')
    return Page(normalize_url(base_url), 200, raw, decode_html(raw), 'text/html', 0)


def preview_csp(assets):
    allowed = "style-src 'unsafe-inline'; "
    if assets:
        allowed = "style-src 'unsafe-inline' https: http:; img-src https: http:; font-src https: http:; "
    return ("default-src 'none'; " + allowed +
            ("base-uri https: http:; " if assets else "base-uri 'none'; ") +
            "form-action 'none'; frame-ancestors 'none'; sandbox")


class PreviewServer(ThreadingHTTPServer):
    daemon_threads = True

    def __init__(self):
        super().__init__(('127.0.0.1', 0), PreviewHandler)
        self.prefix = '/' + secrets.token_urlsafe(24)
        self.origin = f'http://127.0.0.1:{self.server_port}' + self.prefix
        self.pages = OrderedDict()
        self.lock = threading.Lock()

    def store(self, html, assets, owner=None):
        key = self.prefix + '/preview/' + secrets.token_urlsafe(15)
        with self.lock:
            self.pages[key] = (html.encode('utf-8'), assets, owner)
            if owner is not None:
                owned = [k for k, item in self.pages.items() if item[2] == owner]
                for old in owned[:-2]:
                    self.pages.pop(old, None)
            transient = [k for k, item in self.pages.items() if item[2] is None]
            while len(transient) > 12 or (len(transient) > 1 and sum(len(self.pages[k][0]) for k in transient) > 64 * 1024 * 1024):
                self.pages.pop(transient.pop(0), None)
        return f'http://127.0.0.1:{self.server_port}' + key


    def release(self, owner):
        with self.lock:
            for key in [k for k, item in self.pages.items() if item[2] == owner]:
                self.pages.pop(key, None)


class PreviewHandler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def do_GET(self):
        if self.headers.get('Host') != f'127.0.0.1:{self.server.server_port}':
            self.send_error(403)
            return
        with self.server.lock:
            item = self.server.pages.get(urlsplit(self.path).path)
        if item is None:
            self.send_error(404)
            return
        data, assets, _ = item
        self.send_response(200)
        self.send_header('Content-Type', 'text/html; charset=utf-8')
        self.send_header('Content-Length', str(len(data)))
        self.send_header('Content-Security-Policy', preview_csp(assets))
        self.send_header('Referrer-Policy', 'no-referrer')
        self.send_header('X-Content-Type-Options', 'nosniff')
        self.send_header('Cache-Control', 'no-store')
        self.end_headers()
        try:
            self.wfile.write(data)
        except (BrokenPipeError, ConnectionResetError):
            pass


@dataclass(frozen=True)
class HistoryEntry:
    url: str
    snapshot: str | None = None

    @property
    def key(self):
        return (self.url, self.snapshot)


class History:
    def __init__(self):
        self.entries = []
        self.index = -1
        self.cache = OrderedDict()
        self.cache_bytes = 0

    @property
    def urls(self):
        return [entry.url for entry in self.entries]

    def remember(self, page, action='new', index=None, offline=False):
        old = self.entries[index] if action == 'history' else (
            self.entries[self.index] if self.index >= 0 else None)
        snapshot = None
        if offline:
            if action in ('history', 'refresh') and old and old.snapshot:
                snapshot = old.snapshot
            else:
                snapshot = secrets.token_hex(12)
        entry = HistoryEntry(page.url, snapshot)
        if action == 'history':
            self.index = index
            self.entries[index] = entry
        elif action == 'refresh' and self.index >= 0:
            self.entries[self.index] = entry
        elif old != entry:
            del self.entries[self.index + 1:]
            self.entries.append(entry)
            self.entries = self.entries[-100:]
            self.index = len(self.entries) - 1
        previous = self.cache.pop(entry.key, None)
        if previous is not None:
            self.cache_bytes -= len(previous.raw)
        self.cache[entry.key] = page
        self.cache_bytes += len(page.raw)
        while len(self.cache) > 12 or self.cache_bytes > 36 * 1024 * 1024:
            _, evicted = self.cache.popitem(last=False)
            self.cache_bytes -= len(evicted.raw)

    def get(self, url):
        return self._get((url, None))

    def get_at(self, index):
        return self._get(self.entries[index].key)

    def _get(self, key):
        page = self.cache.get(key)
        if page is not None:
            self.cache.move_to_end(key)
        return page


def save_snapshot(path, page):
    """Store the original decoded-transfer bytes and metadata, not remote assets."""
    meta = {'version': 1, 'url': page.url, 'status': page.status,
            'mime': page.mime, 'charset': page.charset, 'headers': list(page.headers),
            'saved_at': datetime.now(timezone.utc).isoformat()}
    encoded = json.dumps(meta, ensure_ascii=False).encode('utf-8')
    if len(encoded) > MAX_ARCHIVE_META or len(page.raw) > MAX_BYTES:
        raise ValueError('Snapshot too large.')
    path = Path(path)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        temporary = Path(tmp.name)
    try:
        with zipfile.ZipFile(temporary, 'w', compression=zipfile.ZIP_DEFLATED) as archive:
            archive.writestr('metadata.json', encoded)
            archive.writestr('page.html', page.raw)
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


def load_snapshot(path):
    with zipfile.ZipFile(path) as archive:
        # Read fixed entries only; never extract to disk.
        for name, limit in (('metadata.json', MAX_ARCHIVE_META), ('page.html', MAX_BYTES)):
            if archive.getinfo(name).file_size > limit:
                raise ValueError('Snapshot entry exceeds the size limit.')
        with archive.open('metadata.json') as f:
            meta = json.loads(f.read(MAX_ARCHIVE_META + 1))
        with archive.open('page.html') as f:
            raw = f.read(MAX_BYTES + 1)
    if not isinstance(meta, dict) or meta.get('version') != 1 or len(raw) > MAX_BYTES:
        raise ValueError('Unsupported or invalid snapshot.')
    mime = meta.get('mime')
    if mime not in ('text/html', 'application/xhtml+xml', 'text/plain'):
        raise ValueError('Invalid snapshot content type.')
    charset = meta.get('charset')
    if charset is not None and not isinstance(charset, str):
        raise ValueError('Invalid snapshot encoding.')
    status = meta.get('status')
    if type(status) is not int or not 100 <= status <= 599:
        raise ValueError('Invalid snapshot status.')
    headers = meta.get('headers', [])
    if not isinstance(headers, list) or not all(isinstance(h, list) and len(h) == 2 and all(isinstance(x, str) for x in h) for h in headers):
        raise ValueError('Invalid snapshot headers.')
    if not isinstance(meta.get('url'), str):
        raise ValueError('Invalid snapshot URL.')
    return Page(normalize_url(meta['url']), status, raw, decode_html(raw, charset), mime, 0, charset, tuple(map(tuple, headers)))


def export_links(path, links):
    with open(path, 'w', encoding='utf-8-sig', newline='') as f:
        writer = csv.writer(f)
        writer.writerow(['Link text', 'URL'])
        for url, label in links:
            # Avoid spreadsheet formula injection from untrusted link labels.
            if label.lstrip().startswith(('=', '+', '-', '@')) or label.startswith(('\t','\r','\n')):
                label = "'" + label
            writer.writerow([label, url])


def page_info(page, preview):
    return '\n'.join([f'Title: {preview.title or "(none)"}', f'URL: {page.url}',
        f'HTTP status: {page.status}', f'Content type: {page.mime}',
        f'Declared encoding: {page.charset or "auto-detected"}', f'HTML size: {len(page.raw):,} bytes',
        f'Fetch time: {page.elapsed:.2f} seconds', f'Unique links: {len(preview.links)}',
        '', 'Selected HTTP response headers:', *(f'{k}: {v}' for k, v in page.headers)])


def bookmark_path():
    return Path.home() / '.html_copy_browser' / 'bookmarks.json'


def read_bookmarks(path):
    try:
        if path.stat().st_size > 1024 * 1024:
            return {}
        obj = json.loads(path.read_text(encoding='utf-8'))
        result = {}
        if isinstance(obj, dict):
            for k, v in obj.items():
                if isinstance(v, str):
                    try:
                        result[normalize_url(k)] = v[:300]
                    except (ValueError, UnicodeError):
                        continue
        return result
    except (OSError, ValueError, UnicodeError, AttributeError):
        return {}


def write_bookmarks(path, bookmarks):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent, delete=False) as stream:
        tmp = Path(stream.name)
    try:
        tmp.write_text(json.dumps(bookmarks, ensure_ascii=False, indent=2), encoding='utf-8')
        tmp.replace(path)
    finally:
        tmp.unlink(missing_ok=True)


def run_gui():
    try:
        from PySide6.QtCore import Qt, QTimer, QUrl, Signal, QSettings
        from PySide6.QtGui import (QKeySequence, QShortcut, QFont, QTextCursor, QTextDocument,
            QColor, QPalette, QActionGroup)
        from PySide6.QtWidgets import (QApplication, QMainWindow, QWidget, QVBoxLayout, QHBoxLayout,
            QPushButton, QLineEdit, QCheckBox, QLabel, QTabWidget, QPlainTextEdit, QTreeWidget,
            QTreeWidgetItem, QHeaderView, QFileDialog, QMessageBox, QProgressBar, QInputDialog)
        from PySide6.QtWebEngineCore import (QWebEnginePage, QWebEngineProfile, QWebEngineSettings,
            QWebEngineUrlRequestInterceptor, QWebEngineUrlRequestInfo, QWebEngineLoadingInfo)
        from PySide6.QtWebEngineWidgets import QWebEngineView
    except ImportError as exc:
        print('PySide6 with Qt WebEngine is required.\nInstall: python -m pip install PySide6\n' + str(exc), file=sys.stderr)
        return 1

    def apply_ui_theme(dark):
        colors = ({'window':'#171b22', 'surface':'#202631', 'field':'#11161e',
                   'text':'#e5eaf2', 'muted':'#a9b5c7', 'border':'#404b5d',
                   'hover':'#303b4c', 'disabled':'#738095', 'accent':'#3477cb',
                   'selection':'#25558a', 'link':'#91c6ff'} if dark else
                  {'window':'#f1f5f9', 'surface':'#ffffff', 'field':'#ffffff',
                   'text':'#15243a', 'muted':'#52637a', 'border':'#b8c5d5',
                   'hover':'#e2ebf6', 'disabled':'#818b99', 'accent':'#2458a6',
                   'selection':'#2458a6', 'link':'#2458a6'})
        c = colors
        palette = QPalette()
        R = QPalette.ColorRole
        G = QPalette.ColorGroup
        for role, color in ((R.Window,c['window']), (R.WindowText,c['text']),
            (R.Base,c['field']), (R.AlternateBase,c['surface']), (R.Text,c['text']),
            (R.Button,c['surface']), (R.ButtonText,c['text']), (R.ToolTipBase,c['surface']),
            (R.ToolTipText,c['text']), (R.Highlight,c['selection']), (R.HighlightedText,'#ffffff'),
            (R.Link,c['link']), (R.PlaceholderText,c['muted'])):
            palette.setColor(role, QColor(color))
        for role in (R.Text, R.WindowText, R.ButtonText):
            palette.setColor(G.Disabled, role, QColor(c['disabled']))
        app.setPalette(palette)
        app.setStyleSheet("""
            QMainWindow, QDialog { background: %(window)s; color: %(text)s; }
            QLabel { color: %(text)s; }
            QLabel#notice { color: %(muted)s; }
            QPushButton { padding: 7px 12px; border: 1px solid %(border)s;
                          border-radius: 5px; background: %(surface)s; color: %(text)s; }
            QPushButton:hover { background: %(hover)s; }
            QPushButton:pressed { background: %(selection)s; color: white; }
            QPushButton:disabled { color: %(disabled)s; background: %(window)s; }
            QPushButton#primary { background: %(accent)s; color: white; border-color: %(accent)s; }
            QLineEdit, QPlainTextEdit, QTreeWidget, QComboBox, QListView {
                background: %(field)s; color: %(text)s; border: 1px solid %(border)s;
                border-radius: 4px; selection-background-color: %(selection)s; selection-color: white;
            }
            QLineEdit { padding: 7px; }
            QLineEdit:focus, QPlainTextEdit:focus, QTreeWidget:focus { border-color: %(accent)s; }
            QHeaderView::section { background: %(surface)s; color: %(text)s;
                border: 0; border-right: 1px solid %(border)s; padding: 6px; }
            QTabWidget::pane { border: 1px solid %(border)s; background: %(surface)s; }
            QTabBar::tab { background: %(window)s; color: %(muted)s; padding: 8px 18px;
                border: 1px solid %(border)s; margin-right: 2px; }
            QTabBar::tab:selected { background: %(surface)s; color: %(text)s;
                border-bottom: 2px solid %(accent)s; }
            QTabBar::tab:hover { background: %(hover)s; }
            QMenuBar, QMenu { background: %(surface)s; color: %(text)s; }
            QMenu::item:selected, QMenuBar::item:selected { background: %(selection)s; color: white; }
            QMenu::separator { height: 1px; background: %(border)s; margin: 4px 8px; }
            QToolTip { background: %(surface)s; color: %(text)s; border: 1px solid %(border)s; }
            QProgressBar { background: %(field)s; border: 0; border-radius: 2px; }
            QProgressBar::chunk { background: %(accent)s; border-radius: 2px; }
        """ % c)

    def set_ui_theme(dark):
        preferences.setValue('dark_ui', dark)
        apply_ui_theme(dark)
        for window in list(windows):
            window.dark_action.setChecked(dark)
            window.light_action.setChecked(not dark)

    class RequestGuard(QWebEngineUrlRequestInterceptor):
        def __init__(self, server, parent):
            super().__init__(parent)
            self.origin = server.origin
            self.assets = False

        def interceptRequest(self, info):
            target = bytes(info.requestUrl().toEncoded()).decode('ascii', 'replace')
            resource = info.resourceType()
            R = QWebEngineUrlRequestInfo.ResourceType
            if bytes(info.requestMethod()) != b'GET':
                info.block(True)
                return
            if resource == R.ResourceTypeMainFrame and (target.startswith(self.origin + '/preview/') or target.startswith(self.origin + '/go?') or target == 'about:blank'):
                return
            if (self.assets and resource in (R.ResourceTypeImage, R.ResourceTypeStylesheet, R.ResourceTypeFontResource)
                    and info.requestUrl().scheme() in ('http', 'https') and bytes(info.requestMethod()) == b'GET'):
                return
            info.block(True)

    class CopyPage(QWebEnginePage):
        follow = Signal(str)

        def __init__(self, profile, server, parent):
            super().__init__(profile, parent)
            self.origin = server.origin

        def acceptNavigationRequest(self, url, kind, is_main_frame):
            target = bytes(url.toEncoded()).decode('ascii', 'replace')
            if not is_main_frame:
                return False
            if target.startswith(self.origin + '/go?'):
                if kind != QWebEnginePage.NavigationType.NavigationTypeLinkClicked:
                    return False
                values = parse_qs(urlsplit(target).query).get('url', [])
                if values:
                    self.follow.emit(values[0])
                return False
            return target.startswith(self.origin + '/preview/') or target == 'about:blank'

        def createWindow(self, kind):
            return None

    class Window(QMainWindow):
        def __init__(self, server):
            super().__init__()
            self.server = server
            self.owner = secrets.token_hex(12)
            self.history = History()
            self.current = None
            self.preview_data = None
            self.source_ready = False
            self.results = queue.Queue()
            self.active = {}
            self.bookmarks = read_bookmarks(bookmark_path())
            self.offline = False
            self.dark_preview = preferences.value('dark_preview', False, type=bool)
            self.pending = None
            self.serial = 0
            self.render_url = ''
            self.rendering = False
            self.setWindowTitle('HTML Copy Browser 4.0')
            self.resize(1250, 850)
            self.setMinimumSize(720, 480)
            root = QWidget()
            self.setCentralWidget(root)
            layout = QVBoxLayout(root)
            layout.setContentsMargins(12, 12, 12, 9)
            layout.setSpacing(8)
            bar = QHBoxLayout()
            layout.addLayout(bar)
            self.back = self.button(bar, '←', lambda: self.step(-1), 'Back (Alt+Left)')
            self.forward = self.button(bar, '→', lambda: self.step(1), 'Forward (Alt+Right)')
            self.reload = self.button(bar, 'Reload', self.refresh)
            self.stop = self.button(bar, 'Stop', self.stop_loading)
            self.address = QLineEdit()
            self.address.setPlaceholderText('Enter a website address, e.g. example.com')
            self.address.returnPressed.connect(self.go)
            bar.addWidget(self.address, 1)
            self.button(bar, 'Fetch HTML', self.go).setObjectName('primary')
            row = QHBoxLayout()
            layout.addLayout(row)
            self.assets = QCheckBox('Load external CSS and images')
            self.assets.setToolTip('Optional: contacts original asset servers. JavaScript remains disabled.')
            self.assets.toggled.connect(self.toggle_assets)
            row.addWidget(self.assets)
            row.addStretch()
            self.copy = self.button(row, 'Copy HTML', self.copy_source)
            self.save = self.button(row, 'Save HTML', self.save_source)
            self.find = QLineEdit()
            self.find.setPlaceholderText('Find in preview / source')
            self.find.returnPressed.connect(self.find_text)
            row.addWidget(self.find)
            self.button(row, 'Find next', self.find_text, 'Find next (F3)')
            self.button(row, 'Previous', lambda: self.find_text(True), 'Find previous (Shift+F3)')
            menu = self.menuBar().addMenu('File')
            menu.addAction('New window', self.new_window)
            menu.addAction('Open saved snapshot…', self.open_snapshot)
            menu.addAction('Open local HTML…', self.open_local)
            menu.addAction('Save snapshot…', self.save_archive)
            menu.addAction('Export offline HTML preview…', self.save_preview)
            menu.addAction('Export extracted text…', self.save_text)
            menu.addAction('Export links CSV…', self.save_links)
            menu.addSeparator()
            menu.addAction('Close window', self.close)
            nav = self.menuBar().addMenu('Navigation')
            nav.addAction('History…', self.show_history)
            nav.addAction('Clear history and cache', self.clear_history)
            nav.addAction('Bookmark this page', self.add_bookmark)
            nav.addAction('Open bookmark…', self.open_bookmark)
            nav.addAction('Remove bookmark…', self.remove_bookmark)
            display = self.menuBar().addMenu('View')
            display.addAction('Zoom in', lambda: self.zoom(0.1))
            display.addAction('Zoom out', lambda: self.zoom(-0.1))
            display.addAction('Reset zoom', lambda: self.view.setZoomFactor(1.0))
            display.addSeparator()
            self.theme_group = QActionGroup(self)
            self.theme_group.setExclusive(True)
            self.dark_action = display.addAction('Dark GUI')
            self.light_action = display.addAction('Light GUI')
            for action, dark in ((self.dark_action, True), (self.light_action, False)):
                action.setCheckable(True)
                self.theme_group.addAction(action)
                action.triggered.connect(lambda checked=False, dark=dark: set_ui_theme(dark))
            dark_ui = preferences.value('dark_ui', True, type=bool)
            self.dark_action.setChecked(dark_ui)
            self.light_action.setChecked(not dark_ui)
            self.preview_action = display.addAction('Dark webpage preview')
            self.preview_action.setCheckable(True)
            self.preview_action.setChecked(self.dark_preview)
            self.preview_action.toggled.connect(self.toggle_preview_theme)
            self.wrap_action = display.addAction('Wrap HTML source lines')
            self.wrap_action.setCheckable(True)
            self.wrap_action.setChecked(preferences.value('wrap_source', False, type=bool))
            self.wrap_action.toggled.connect(self.toggle_wrap)

            self.progress = QProgressBar()
            self.progress.setRange(0, 0)
            self.progress.setFixedHeight(5)
            self.progress.setTextVisible(False)
            self.progress.hide()
            layout.addWidget(self.progress)
            self.notice = QLabel('Read-only HTML copies • JavaScript and forms disabled • External assets off by default')
            self.notice.setObjectName('notice')
            self.notice.setWordWrap(True)
            layout.addWidget(self.notice)
            self.tabs = QTabWidget()
            layout.addWidget(self.tabs, 1)
            self.view = QWebEngineView()
            # A WebEngine profile must outlive every page using it.
            self.profile = QWebEngineProfile(QApplication.instance())
            self.guard = RequestGuard(server, self.profile)
            self.profile.setUrlRequestInterceptor(self.guard)
            self.profile.downloadRequested.connect(lambda download: download.cancel())
            self.webpage = CopyPage(self.profile, server, self.view)
            self.webpage.destroyed.connect(self.profile.deleteLater)
            self.view.setPage(self.webpage)
            self.webpage.setBackgroundColor(QColor('#161a21' if self.dark_preview else '#ffffff'))
            self.view.setContextMenuPolicy(Qt.ContextMenuPolicy.NoContextMenu)
            self.webpage.loadingChanged.connect(self.render_changed)
            self.webpage.follow.connect(self.navigate, Qt.ConnectionType.QueuedConnection)
            settings = self.webpage.settings()
            A = QWebEngineSettings.WebAttribute
            for name in ('JavascriptEnabled', 'JavascriptCanOpenWindows', 'PluginsEnabled',
                         'LocalContentCanAccessFileUrls', 'LocalContentCanAccessRemoteUrls',
                         'HyperlinkAuditingEnabled', 'DnsPrefetchEnabled', 'LocalStorageEnabled',
                         'ScreenCaptureEnabled', 'AllowRunningInsecureContent'):
                if hasattr(A, name):
                    settings.setAttribute(getattr(A, name), False)
            self.tabs.addTab(self.view, 'Page preview')
            self.source = QPlainTextEdit()
            self.source.setReadOnly(True)
            self.toggle_wrap(self.wrap_action.isChecked())
            self.source.setFont(QFont('Consolas', 10))
            self.tabs.addTab(self.source, 'HTML source')
            links_panel = QWidget()
            links_layout = QVBoxLayout(links_panel)
            filter_row = QHBoxLayout()
            links_layout.addLayout(filter_row)
            self.filter = QLineEdit()
            self.filter.setPlaceholderText('Filter by link text or address')
            self.filter.textChanged.connect(self.filter_links)
            filter_row.addWidget(self.filter, 1)
            self.button(filter_row, 'Open selected', self.open_selected)
            self.button(filter_row, 'Copy URL', self.copy_selected)
            self.links = QTreeWidget()
            self.links.setHeaderLabels(['Link text', 'Destination URL'])
            self.links.setRootIsDecorated(False)
            self.links.setUniformRowHeights(True)
            self.links.header().setSectionResizeMode(0, QHeaderView.ResizeMode.Interactive)
            self.links.header().setSectionResizeMode(1, QHeaderView.ResizeMode.Stretch)
            self.links.setColumnWidth(0, 300)
            self.links.itemActivated.connect(lambda item, col: self.open_selected())
            links_layout.addWidget(self.links)
            self.tabs.addTab(links_panel, 'Links')
            self.text_view = QPlainTextEdit()
            self.text_view.setReadOnly(True)
            self.tabs.addTab(self.text_view, 'Extracted text')
            self.info_view = QPlainTextEdit()
            self.info_view.setReadOnly(True)
            self.tabs.addTab(self.info_view, 'Page info')
            self.tabs.currentChanged.connect(self.tab_changed)
            self.status = QLabel('Ready. Enter a URL to start.')
            self.status.setWordWrap(True)
            self.status.setTextFormat(Qt.TextFormat.PlainText)
            layout.addWidget(self.status)
            self.shortcuts = []
            for key, action in [('Ctrl+L', self.focus_address), ('Alt+Left', lambda: self.step(-1)),
                                ('Alt+Right', lambda: self.step(1)), ('Ctrl+R', self.refresh),
                                ('F5', self.refresh), ('Escape', self.stop_loading), ('Ctrl+F', self.focus_find),
                                ('Ctrl+S', self.save_source), ('Ctrl+U', lambda: self.tabs.setCurrentIndex(1)),
                                ('Ctrl+D', self.add_bookmark), ('Ctrl+H', self.show_history), ('Ctrl+N', self.new_window),
                                ('Ctrl++', lambda: self.zoom(0.1)), ('Ctrl+-', lambda: self.zoom(-0.1)),
                                ('Ctrl+Shift+D', lambda: set_ui_theme(not self.dark_action.isChecked())),
                                ('F3', self.find_text), ('Shift+F3', lambda: self.find_text(True))]:
                shortcut = QShortcut(QKeySequence(key), self)
                shortcut.activated.connect(action)
                self.shortcuts.append(shortcut)
            self.timer = QTimer(self)
            self.timer.timeout.connect(self.poll)
            self.timer.start(60)
            self.update_buttons()

        def button(self, layout, text, callback, tooltip=None):
            button = QPushButton(text)
            button.clicked.connect(callback)
            if tooltip:
                button.setToolTip(tooltip)
            layout.addWidget(button)
            return button

        def focus_address(self):
            self.address.setFocus()
            self.address.selectAll()

        def focus_find(self):
            field = self.filter if self.tabs.currentIndex() == 2 else self.find
            field.setFocus()
            field.selectAll()

        def go(self):
            self.navigate(self.address.text())

        def navigate(self, value, action='new', index=None):
            try:
                url = normalize_url(value)
            except (ValueError, UnicodeError) as exc:
                self.status.setText(str(exc))
                return
            if action == 'history':
                if index is None or not 0 <= index < len(self.history.entries) or self.history.entries[index].url != url:
                    self.status.setText('History changed. Select the page again.')
                    return
                entry = self.history.entries[index]
                cached = self.history.get_at(index)
                if cached is not None:
                    self.cancel(silent=True)
                    self.show_page(cached, action, index, offline=entry.snapshot is not None)
                    return
                if entry.snapshot is not None:
                    self.status.setText('This offline snapshot was evicted from memory. Reopen its saved .htmlcopy file; no network request was made.')
                    return
            if action == 'new' and self.current and urldefrag(url)[0] == urldefrag(self.current.url)[0] and url != self.current.url:
                self.cancel(silent=True)
                self.show_page(replace(self.current, url=url), action, index, offline=self.offline)
                return
            if len(self.active) >= 3:
                self.status.setText('Three network requests are still finishing. Try again shortly.')
                return
            self.cancel(silent=True)
            self.view.stop()
            self.serial += 1
            job = self.serial
            self.pending = (job, action, index)
            assets = self.assets.isChecked()
            token = threading.Event()
            self.active[job] = token
            self.address.setText(url)
            self.status.setText('Fetching HTML: ' + url)
            self.progress.setRange(0, 0)
            self.progress.show()
            self.update_buttons()
            def worker():
                try:
                    last = [0.0]
                    def progress(size, total):
                        now = time.monotonic()
                        if now - last[0] >= 0.1:
                            last[0] = now
                            self.results.put((job, None, (size, total)))
                    result = fetch_page(url, token, progress)
                    check_cancel(token)
                    prepared = make_preview(result, self.server.origin, assets)
                    check_cancel(token)
                    self.results.put((job, (result, prepared, assets), None))
                except Exception as exc:
                    self.results.put((job, None, str(exc) or type(exc).__name__))
            threading.Thread(target=worker, daemon=True).start()

        def poll(self):
            while True:
                try:
                    job, page, error = self.results.get_nowait()
                except queue.Empty:
                    break
                if isinstance(error, tuple):
                    if self.pending and self.pending[0] == job:
                        size, total = error
                        self.status.setText(f'Fetching HTML: {size:,} bytes' + (f' / {total:,}' if total else ''))
                        if total:
                            self.progress.setRange(0, total)
                            self.progress.setValue(min(size, total))
                    continue
                self.active.pop(job, None)
                if self.pending is None or self.pending[0] != job:
                    continue
                _, action, index = self.pending
                self.pending = None
                self.progress.hide()
                if error:
                    self.status.setText('Could not fetch page: ' + error + (' | Previous page still displayed: ' + self.current.url if self.current else ''))
                    self.update_buttons()
                else:
                    result, prepared, assets = page
                    self.show_page(result, action, index, prepared=prepared if assets == self.assets.isChecked() else None)

        def cancel(self, silent=False):
            if self.pending is None:
                return
            job = self.pending[0]
            if job in self.active:
                self.active[job].set()
            self.pending = None
            self.progress.hide()
            if self.current:
                self.address.setText(self.current.url)
            if not silent:
                self.status.setText('Request cancelled. A blocked network read may take time to finish.')
            self.update_buttons()

        def update_buttons(self):
            self.back.setEnabled(self.history.index > 0)
            self.forward.setEnabled(0 <= self.history.index < len(self.history.urls) - 1)
            self.reload.setEnabled(True)
            self.stop.setEnabled(self.pending is not None or self.rendering)
            self.copy.setEnabled(self.current is not None)
            self.save.setEnabled(self.current is not None)

        def step(self, offset):
            index = self.history.index + offset
            if 0 <= index < len(self.history.urls):
                self.navigate(self.history.urls[index], 'history', index)

        def refresh(self):
            if self.current and self.offline:
                self.cancel(silent=True)
                self.show_page(self.current, 'refresh', None, offline=True)
            elif self.current:
                self.navigate(self.current.url, 'refresh')
            else:
                self.go()

        def stop_loading(self):
            self.cancel()
            if self.rendering:
                self.view.stop()
                self.rendering = False
                self.status.setText('Preview loading stopped.')
                self.update_buttons()

        def show_page(self, page, action, index, offline=False, prepared=None):
            enabled = self.assets.isChecked() and not offline
            try:
                preview = prepared if prepared is not None and not offline else make_preview(page, self.server.origin, enabled)
                render_url = self.server.store(themed_preview(preview.html, self.dark_preview), enabled, self.owner)
            except Exception as exc:
                self.status.setText('Could not prepare page: ' + str(exc))
                self.update_buttons()
                return
            self.offline = offline
            self.assets.blockSignals(True)
            self.assets.setChecked(enabled)
            self.assets.setEnabled(not offline)
            self.assets.blockSignals(False)
            self.history.remember(page, action, index, offline=offline)
            self.current = page
            self.address.setText(page.url)
            self.setWindowTitle((preview.title + ' — ' if preview.title else '') + 'HTML Copy Browser 4.0')
            self.source_ready = False
            self.source.clear()
            self.text_view.clear()
            self.info_view.clear()
            self.install_preview(preview, render_url)
            self.tab_changed(self.tabs.currentIndex())
            self.update_buttons()

        def toggle_wrap(self, enabled):
            preferences.setValue('wrap_source', enabled)
            self.source.setLineWrapMode(QPlainTextEdit.LineWrapMode.WidgetWidth if enabled else QPlainTextEdit.LineWrapMode.NoWrap)

        def toggle_preview_theme(self, enabled):
            self.dark_preview = enabled
            preferences.setValue('dark_preview', enabled)
            self.webpage.setBackgroundColor(QColor('#161a21' if enabled else '#ffffff'))
            if self.current and self.preview_data:
                try:
                    assets = self.assets.isChecked() and not self.offline
                    url = self.server.store(themed_preview(self.preview_data.html, enabled), assets, self.owner)
                    self.load_render(url)
                except Exception as exc:
                    self.status.setText('Could not update preview theme: ' + str(exc))

        def load_render(self, render_url):
            self.guard.assets = self.assets.isChecked() and not self.offline
            self.view.stop()
            self.render_url = render_url
            fragment = urlsplit(self.current.url).fragment
            url = QUrl.fromEncoded((render_url + ('#' + fragment if fragment else '')).encode('ascii'))
            self.rendering = True
            self.view.setUrl(url)
            self.update_buttons()

        def install_preview(self, preview, render_url):
            self.preview_data = preview
            self.load_render(render_url)
            self.links.setUpdatesEnabled(False)
            try:
                self.links.clear()
                self.links.addTopLevelItems([QTreeWidgetItem([label, target]) for target, label in preview.links])
                self.filter_links(self.filter.text())
            finally:
                self.links.setUpdatesEnabled(True)
            count = str(len(preview.links)) + ('+' if len(preview.links) == MAX_LINKS else '')
            self.tabs.setTabText(2, 'Links (' + count + ')')
            p = self.current
            self.status.setText(('Offline snapshot | ' if self.offline else '') + f'HTTP {p.status} | {len(p.raw):,} bytes | {count} links | {p.elapsed:.2f} s | {p.url}')

        def render_changed(self, info):
            target = bytes(info.url().toEncoded()).decode('ascii', 'replace')
            if urldefrag(target)[0] != self.render_url:
                return
            status = info.status()
            S = QWebEngineLoadingInfo.LoadStatus
            self.rendering = status == S.LoadStartedStatus
            self.update_buttons()
            if status == S.LoadFailedStatus and self.pending is None:
                self.status.setText('Preview failed: ' + info.errorString() + ' | Try reloading or disabling external assets.')

        def toggle_assets(self, enabled):
            if self.offline:
                return
            self.guard.assets = enabled
            if self.current:
                try:
                    preview = make_preview(self.current, self.server.origin, enabled)
                    self.install_preview(preview, self.server.store(themed_preview(preview.html, self.dark_preview), enabled, self.owner))
                    self.tab_changed(self.tabs.currentIndex())
                except Exception as exc:
                    self.status.setText('Could not rebuild preview: ' + str(exc))

        def tab_changed(self, index):
            if index == 1 and self.current and not self.source_ready:
                self.source.setPlainText(self.current.source)
                self.source_ready = True
            elif index == 3 and self.preview_data:
                self.text_view.setPlainText(self.preview_data.text)
            elif index == 4 and self.current and self.preview_data:
                self.info_view.setPlainText(page_info(self.current, self.preview_data))

        def copy_source(self):
            if self.current:
                QApplication.clipboard().setText(self.current.source)
                self.status.setText('HTML source copied to clipboard.')

        def save_source(self):
            if not self.current:
                return
            file, _ = QFileDialog.getSaveFileName(self, 'Save original HTML', 'page.html', 'HTML (*.html *.htm);;All files (*)')
            if file:
                try:
                    Path(file).write_bytes(self.current.raw)
                    self.status.setText('Original response saved: ' + file)
                except OSError as exc:
                    QMessageBox.warning(self, 'Save failed', str(exc))

        def filter_links(self, value):
            q = value.casefold()
            for i in range(self.links.topLevelItemCount()):
                item = self.links.topLevelItem(i)
                item.setHidden(q not in (item.text(0) + ' ' + item.text(1)).casefold())

        def open_selected(self):
            item = self.links.currentItem()
            if item and not item.isHidden():
                self.tabs.setCurrentIndex(0)
                self.navigate(item.text(1))

        def copy_selected(self):
            item = self.links.currentItem()
            if item and not item.isHidden():
                QApplication.clipboard().setText(item.text(1))
                self.status.setText('Link address copied.')

        def find_text(self, backward=False):
            if self.tabs.currentIndex() == 2:
                self.filter.setText(self.find.text())
                return
            text = self.find.text()
            if not text:
                self.view.findText('')
                return
            if self.tabs.currentIndex() == 0:
                flags = QWebEnginePage.FindFlag.FindBackward if backward else QWebEnginePage.FindFlag(0)
                self.view.findText(text, flags)
            else:
                field = {1: self.source, 3: self.text_view, 4: self.info_view}[self.tabs.currentIndex()]
                flags = QTextDocument.FindFlag.FindBackward if backward else QTextDocument.FindFlag(0)
                if not field.find(text, flags):
                    field.moveCursor(QTextCursor.MoveOperation.End if backward else QTextCursor.MoveOperation.Start)
                    if not field.find(text, flags):
                        self.status.setText('No matches.')
                        return
                self.status.setText('Match found.')

        def new_window(self):
            child = Window(self.server)
            child.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose)
            windows.append(child)
            child.destroyed.connect(lambda *args: windows.remove(child) if child in windows else None)
            child.show()

        def zoom(self, delta):
            self.view.setZoomFactor(max(0.25, min(5.0, self.view.zoomFactor() + delta)))

        def save_file(self, title, filename, pattern, writer):
            if not self.current:
                self.status.setText('Fetch or open a page first.')
                return
            path, _ = QFileDialog.getSaveFileName(self, title, filename, pattern)
            if path:
                try:
                    writer(Path(path))
                    self.status.setText('Saved: ' + path)
                except Exception as exc:
                    QMessageBox.warning(self, 'Save failed', str(exc))

        def save_archive(self):
            self.save_file('Save snapshot', 'page.htmlcopy', 'HTML Copy snapshot (*.htmlcopy)', lambda path: save_snapshot(path, self.current))

        def open_snapshot(self):
            path, _ = QFileDialog.getOpenFileName(self, 'Open snapshot', '', 'HTML Copy snapshot (*.htmlcopy);;All files (*)')
            if not path:
                return
            try:
                page = load_snapshot(path)
                self.cancel(silent=True)
                self.assets.blockSignals(True)
                self.assets.setChecked(False)
                self.assets.blockSignals(False)
                self.show_page(page, 'new', None, offline=True)
                self.tabs.setCurrentIndex(0)
            except Exception as exc:
                QMessageBox.warning(self, 'Cannot open snapshot', str(exc))

        def open_local(self):
            path, _ = QFileDialog.getOpenFileName(self, 'Open local HTML', '', 'HTML (*.html *.htm *.xhtml);;All files (*)')
            if not path:
                return
            base, ok = QInputDialog.getText(self, 'Original page address',
                'Enter the original HTTP(S) URL to resolve relative links:', text=self.current.url if self.current else 'https://example.com/')
            if not ok:
                return
            try:
                page = read_local_html(path, base)
                self.cancel(silent=True)
                self.show_page(page, 'new', None, offline=True)
                self.tabs.setCurrentIndex(0)
            except Exception as exc:
                QMessageBox.warning(self, 'Cannot open HTML', str(exc))

        def save_preview(self):
            self.save_file('Export read-only HTML', 'preview.html', 'HTML (*.html)', lambda path: path.write_text(make_preview(self.current, None, False).html, encoding='utf-8'))

        def save_text(self):
            self.save_file('Export text', 'page.txt', 'Text (*.txt)', lambda path: path.write_text(self.preview_data.text, encoding='utf-8'))

        def save_links(self):
            self.save_file('Export links', 'links.csv', 'CSV (*.csv)', lambda path: export_links(path, self.preview_data.links))

        def show_history(self):
            if not self.history.urls:
                self.status.setText('No browsing history yet.')
                return
            self.cancel(silent=True)
            labels = [f'{i+1}. {entry.url}' + (' [offline]' if entry.snapshot else '') for i, entry in enumerate(self.history.entries)]
            value, ok = QInputDialog.getItem(self, 'History', 'Select a page:', labels, max(0, self.history.index), False)
            if ok:
                index = labels.index(value)
                self.navigate(self.history.urls[index], 'history', index)

        def clear_history(self):
            self.cancel(silent=True)
            self.history = History()
            if self.current:
                self.history.remember(self.current, offline=self.offline)
            self.update_buttons()
            self.status.setText('History and cache cleared, except current page.')

        def add_bookmark(self):
            if not self.current:
                self.status.setText('Fetch a page first.')
                return
            title, ok = QInputDialog.getText(self, 'Bookmark', 'Name:', text=self.preview_data.title or self.current.url)
            if ok:
                bookmarks = read_bookmarks(bookmark_path())
                bookmarks[self.current.url] = title.strip()[:300] or self.current.url
                self.store_bookmarks(bookmarks)

        def store_bookmarks(self, bookmarks):
            try:
                write_bookmarks(bookmark_path(), bookmarks)
                self.bookmarks = bookmarks
                self.status.setText('Bookmarks saved.')
            except OSError as exc:
                QMessageBox.warning(self, 'Bookmark error', str(exc))

        def choose_bookmark(self):
            self.bookmarks = read_bookmarks(bookmark_path())
            urls = list(self.bookmarks)
            if not urls:
                self.status.setText('No saved bookmarks.')
                return None
            labels = [f'{i+1}. {self.bookmarks[url]} — {url}' for i, url in enumerate(urls)]
            value, ok = QInputDialog.getItem(self, 'Bookmarks', 'Select a bookmark:', labels, 0, False)
            return urls[labels.index(value)] if ok else None

        def open_bookmark(self):
            url = self.choose_bookmark()
            if url:
                self.navigate(url)

        def remove_bookmark(self):
            url = self.choose_bookmark()
            if url:
                bookmarks = dict(self.bookmarks)
                bookmarks.pop(url, None)
                self.store_bookmarks(bookmarks)

        def closeEvent(self, event):
            self.timer.stop()
            self.view.stop()
            for token in self.active.values():
                token.set()
            self.pending = None
            self.server.release(self.owner)
            super().closeEvent(event)

    app = QApplication(sys.argv[:1])
    app.setApplicationName('HTML Copy Browser')
    app.setStyle('Fusion')
    preferences = QSettings('HTMLCopyBrowser', 'Desktop')
    apply_ui_theme(preferences.value('dark_ui', True, type=bool))
    server = PreviewServer()
    threading.Thread(target=server.serve_forever, daemon=True).start()
    windows = []
    window = Window(server)
    window.setAttribute(Qt.WidgetAttribute.WA_DeleteOnClose)
    windows.append(window)
    window.destroyed.connect(lambda *args: windows.remove(window) if window in windows else None)
    window.show()
    try:
        return app.exec()
    finally:
        server.shutdown()
        server.server_close()


class CoreTests(unittest.TestCase):
    def test_preview_theme_is_non_destructive(self):
        for mime in ('text/html', 'text/plain'):
            raw = b'<p>Hello</p>'
            page = Page('https://example.com/', 200, raw, raw.decode(), mime, 0)
            preview = make_preview(page, 'http://127.0.0.1:1234/test', False)
            dark = themed_preview(preview.html, True)
            self.assertIn('color-scheme: dark', dark)
            self.assertEqual(dark.replace(DARK_PREVIEW_STYLE, '', 1), preview.html)
            self.assertEqual(themed_preview(preview.html), preview.html)
            self.assertNotIn(DARK_PREVIEW_STYLE, make_preview(page, None, False).html)
            self.assertEqual(page.raw, raw)
        with self.assertRaises(ValueError):
            themed_preview('not a preview', True)

    def test_local_html(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'page.html'
            raw = b'<meta charset=utf-8><a href="next">Next</a>'
            path.write_bytes(raw)
            page = read_local_html(path, 'https://example.com/dir/page')
            self.assertEqual(page.raw, raw)
            self.assertEqual(make_preview(page, None, False).links, (('https://example.com/dir/next', 'Next'),))
            with self.assertRaises(ValueError):
                read_local_html(path, 'file:///secret')
            with path.open('wb') as stream:
                stream.truncate(MAX_BYTES + 1)
            with self.assertRaises(ValueError):
                read_local_html(path, 'https://example.com/')

    def test_normalize(self):
        self.assertEqual(normalize_url('example.com:8080/a b'), 'https://example.com:8080/a%20b')
        for bad in ('file:///test', 'javascript:alert(1)', 'https://user:pass@example.com', 'https://example.com:99999'):
            with self.assertRaises(ValueError):
                normalize_url(bad)

    def test_preview(self):
        page = Page('https://example.com/dir/page', 200, b'', '<html><head><base href="/other/"><title>A &amp; B</title></head><body><script>alert(1)</script><iframe src="x"></iframe><a onclick="bad()" href="next">Next &amp; more</a><a href="javascript:bad()">Bad</a><img src="a.png" alt="A"><form action="/send"><input name="password"></form></body></html>', 'text/html', 0)
        result = make_preview(page, 'http://127.0.0.1:1234/token', False)
        self.assertEqual(result.title, 'A & B')
        self.assertEqual(result.links, (('https://example.com/other/next', 'Next & more'),))
        self.assertNotIn('onclick', result.html)
        self.assertNotIn('<script', result.html)
        self.assertNotIn('<iframe', result.html)
        self.assertNotIn('<input', result.html)
        self.assertIn('[Image: A]', result.html)
        self.assertIn('/go?url=', result.html)
        result = make_preview(page, 'http://127.0.0.1:1234/token', True)
        self.assertIn('https://example.com/other/a.png', result.html)
        self.assertIn('<base href="https://example.com/other/">', result.html)
        self.assertIn("form-action 'none'", preview_csp(True))

    def test_compression(self):
        raw = b'<p>Hello</p>'
        self.assertEqual(decompress(gzip.compress(raw), 'gzip'), raw)
        self.assertEqual(decompress(zlib.compress(raw), 'deflate'), raw)
        with self.assertRaises(ValueError):
            decompress(gzip.compress(b'a' * (MAX_BYTES + 1)), 'gzip')

    def test_history(self):
        h = History()
        def p(url): return Page(url, 200, b'a', 'a', 'text/html', 0)
        a, b, c = map(p, ('https://a.com/', 'https://b.com/', 'https://c.com/'))
        h.remember(a); h.remember(b); h.remember(a, 'history', 0); h.remember(c)
        self.assertEqual(h.urls, [a.url, c.url])
        self.assertEqual(h.index, 1)
        self.assertEqual(h.get(a.url), a)

    def test_snapshot_and_exports(self):
        import tempfile
        raw = '<title>Résumé</title><p>First &amp; second</p><script>hidden</script><a href="/next">=formula</a>'.encode('utf-8')
        page = Page('https://example.com/', 200, raw, raw.decode(), 'text/html', 0.1, 'utf-8', (('Content-Type','text/html'),))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'page.htmlcopy'
            save_snapshot(path, page)
            restored = load_snapshot(path)
            self.assertEqual(restored.raw, raw)
            self.assertEqual(restored.source, page.source)
            self.assertEqual(restored.url, page.url)
            self.assertEqual(restored.headers, page.headers)
            preview = make_preview(restored, None, True)
            self.assertIn('First & second', preview.text)
            self.assertNotIn('hidden', preview.text)
            self.assertNotIn('Résumé', preview.text)
            self.assertIn('href="https://example.com/next"', preview.html)
            self.assertIn('Content-Security-Policy', preview.html)
            self.assertNotIn('<script', preview.html)
            csvpath = Path(directory) / 'links.csv'
            export_links(csvpath, preview.links)
            with csvpath.open(encoding='utf-8-sig', newline='') as f:
                rows = list(csv.reader(f))
            self.assertEqual(rows[1], ["'=formula", 'https://example.com/next'])
            b = Path(directory) / 'bookmarks.json'
            write_bookmarks(b, {page.url: 'Résumé'})
            self.assertEqual(read_bookmarks(b), {page.url: 'Résumé'})
            with zipfile.ZipFile(path, 'w') as archive:
                archive.writestr('metadata.json', '{}')
                archive.writestr('page.html', b'')
            with self.assertRaises(ValueError):
                load_snapshot(path)

    def test_responsive_images(self):
        source = '<picture><source srcset="small.webp 1x, /large.webp 2x"><img data-original="pic.jpg" srcset="javascript:bad 1x, safe.jpg 2x"></picture>'
        page = Page('https://example.com/dir/page', 200, b'', source, 'text/html', 0)
        preview = make_preview(page, 'http://127.0.0.1:1234/test', True)
        self.assertIn('https://example.com/dir/small.webp 1x', preview.html)
        self.assertIn('https://example.com/large.webp 2x', preview.html)
        self.assertIn('https://example.com/dir/pic.jpg', preview.html)
        self.assertNotIn('javascript:', preview.html)
        self.assertNotIn('srcset', make_preview(page, None, False).html)

    def test_cancel_and_offline_history(self):
        token = threading.Event()
        token.set()
        with self.assertRaises(Cancelled):
            fetch_page('https://example.com', token)
        h = History()
        p = Page('https://example.com/', 200, b'a', 'a', 'text/html', 0)
        h.remember(p, offline=True)
        self.assertIsNotNone(h.entries[h.index].snapshot)
        h.remember(p, 'refresh')
        self.assertIsNone(h.entries[h.index].snapshot)

    def test_history_distinct_snapshots_and_eviction(self):
        h = History()
        url = 'https://example.com/'
        online = Page(url, 200, b'live', 'live', 'text/html', 0)
        first = replace(online, raw=b'first', source='first')
        second = replace(online, raw=b'second', source='second')
        h.remember(online)
        h.remember(first, offline=True)
        h.remember(second, offline=True)
        self.assertEqual(h.get_at(0), online)
        self.assertEqual(h.get_at(1), first)
        self.assertEqual(h.get_at(2), second)
        h.remember(first, 'history', 1, offline=True)
        self.assertEqual(h.get_at(2), second)
        h.remember(online)
        self.assertEqual(len(h.entries), 3)
        self.assertIsNone(h.entries[-1].snapshot)
        for i in range(20):
            h.remember(replace(online, url=f'https://example.com/{i}'))
        self.assertIsNone(h.get_at(1))
        self.assertIsNotNone(h.entries[1].snapshot)
        self.assertLessEqual(len(h.cache), 12)

    def test_preview_malformed_and_repeated_links(self):
        page = Page('https://example.com/dir/page', 200, b'',
            '<template><base href="https://wrong.example/"></template>'
            '<svg><math></svg><base href="/right/">'
            '<a href="first" href="wrong"><img alt="Image link" src="a.png"></a>'
            '<a href="first">Repeated</a><a href="second">Second</a>', 'text/html', 0)
        result = make_preview(page, None, False)
        self.assertEqual(result.links, (('https://example.com/right/first', 'Image link'),
                                       ('https://example.com/right/second', 'Second')))
        self.assertNotIn('wrong.example', result.html)
        self.assertIn('Image link', result.text)
        self.assertNotIn('<svg', result.html)

    def test_preview_window_ownership(self):
        server = PreviewServer()
        try:
            first = server.store('first window', False, 'one')
            for i in range(25):
                server.store('second window ' + str(i), False, 'two')
            self.assertIn(urlsplit(first).path, server.pages)
            self.assertEqual(len(server.pages), 3)
            server.release('two')
            self.assertEqual(len(server.pages), 1)
        finally:
            server.server_close()

    def test_encoding_and_url_edge_cases(self):
        self.assertEqual(decode_html('Test café'.encode('utf-32')), 'Test café')
        self.assertEqual(decode_html(b'<meta charset=cp1252>\x80'), '<meta charset=cp1252>€')
        self.assertEqual(normalize_url('http://[::1]:8080/'), 'http://[::1]:8080/')
        self.assertEqual(normalize_url('https://bücher.example/a b'), 'https://xn--bcher-kva.example/a%20b')
        for url in ('https://bad<host/', 'https://example.com:0/', 'https://./'):
            with self.assertRaises(ValueError):
                normalize_url(url)
        raw = b'<p>layered</p>'
        self.assertEqual(decompress(zlib.compress(gzip.compress(raw)), 'gzip, deflate'), raw)
        self.assertEqual(decompress(gzip.compress(raw), 'x-gzip'), raw)
        obj = zlib.compressobj(wbits=-zlib.MAX_WBITS)
        self.assertEqual(decompress(obj.compress(raw) + obj.flush(), 'deflate'), raw)
        with self.assertRaises((ValueError, zlib.error)):
            decompress(zlib.compress(raw)[:-2], 'deflate')

    def test_corrupt_bookmark_entry(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'bookmarks.json'
            path.write_text(json.dumps({'javascript:bad': 'Invalid', 'https://example.com/': 'Valid'}), encoding='utf-8')
            self.assertEqual(read_bookmarks(path), {'https://example.com/': 'Valid'})

    def test_fetch_and_server(self):
        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args): pass
            def do_GET(self):
                if self.path in ('/redirect', '/loop'):
                    self.send_response(302); self.send_header('Location', '/page' if self.path == '/redirect' else '/loop'); self.end_headers(); return
                if self.path == '/truncated':
                    self.send_response(200)
                    self.send_header('Content-Type', 'text/html')
                    self.send_header('Content-Length', '1000')
                    self.end_headers(); self.wfile.write(b'short'); return
                body = gzip.compress(b'<h1>Test</h1><a href="/next">Next</a>')
                self.send_response(404 if self.path == '/missing' else 200)
                self.send_header('Content-Type', 'text/html; charset=utf-8')
                self.send_header('Content-Encoding', 'gzip'); self.end_headers(); self.wfile.write(body)
        upstream = ThreadingHTTPServer(('127.0.0.1', 0), Handler)
        preview = PreviewServer()
        for server in (upstream, preview): threading.Thread(target=server.serve_forever, daemon=True).start()
        try:
            url = f'http://127.0.0.1:{upstream.server_port}'
            page = fetch_page(url + '/redirect#section')
            self.assertEqual(page.url, url + '/page#section')
            self.assertEqual(page.status, 200)
            self.assertEqual(fetch_page(url + '/missing').status, 404)
            with self.assertRaises((ValueError, OSError)):
                fetch_page(url + '/truncated')
            with self.assertRaises(HTTPError):
                fetch_page(url + '/loop')
            rendered = make_preview(page, preview.origin, False)
            with build_opener().open(preview.store(rendered.html, False)) as response:
                self.assertIn(b'<h1>Test</h1>', response.read())
                self.assertIn("default-src 'none'", response.headers['Content-Security-Policy'])
        finally:
            for server in (upstream, preview): server.shutdown(); server.server_close()


if __name__ == '__main__':
    if '--self-test' in sys.argv:
        unittest.main(argv=[sys.argv[0]], verbosity=2)
    else:
        sys.exit(run_gui())
