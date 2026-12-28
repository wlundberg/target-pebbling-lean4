"""Check local documentation links or, with --external, their web destinations."""

import argparse
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from http.client import HTTPException
import json
from pathlib import Path
import posixpath
import re
import subprocess
import time
from urllib.error import HTTPError
from urllib.parse import unquote, urlsplit
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]


def read_markdown(path):
    """Collect headings and inline destinations, including both parts of a linked badge."""
    headings, links = set(), []
    fence = None
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if fence:
            if line.lstrip().startswith(fence):
                fence = None
            continue
        if line.lstrip().startswith(("~~~", "```")):
            fence = line.lstrip()[:3]
            continue
        heading = re.match(r"^#{1,6}\s+(.+)", line)
        if heading:
            slug = re.sub(r"[^\w -]", "", heading[1].strip().lower()).replace(" ", "-")
            anchor, n = slug, 0
            while anchor in headings:
                n += 1
                anchor = f"{slug}-{n}"
            headings.add(anchor)
        for label, href in re.findall(r"(?:\[([^\[\]]*))?\]\(([^)]*)\)", line):
            links.append((number, label.strip("`"), href.strip()))
    return headings, links


def local_error(name, label, url, files, headings, modules):
    target = name
    if url.path:
        target = posixpath.normpath(posixpath.join(posixpath.dirname(name), unquote(url.path)))
    if target not in files:
        return "missing tracked file"
    fragment = unquote(url.fragment)
    if not fragment:
        return None
    if target in headings:
        return None if fragment in headings[target] else "missing Markdown heading"
    match = re.fullmatch(r"L(\d+)(?:-L(\d+))?", fragment)
    if target.endswith(".lean") and not match:
        return "invalid Lean line reference"
    if match:
        lines = (ROOT / target).read_text(encoding="utf-8").splitlines()
        start, end = int(match[1]), int(match[2] or match[1])
        if not 1 <= start <= end <= len(lines):
            return "invalid line range"
        # A line can still exist after the theorem it pointed to has moved.
        if target.endswith(".lean") and label.startswith(("GP.", "FP.", "TP.")):
            short = label.rsplit(".", 1)[-1]
            if (modules.get(label) != Path(target).stem or
                    not re.match(rf"\s*(?:theorem|lemma)\s+{re.escape(short)}(?=\s|:|$)", lines[start - 1])):
                return f"expected declaration of {label}"
    return None


def http_error(url):
    headers = {"User-Agent": "target-pebbling-lean4 link checker (+https://github.com/wlundberg/target-pebbling-lean4)"}
    if urlsplit(url).hostname == "orcid.org":
        headers["Accept"] = "application/vnd.orcid+json"
    for attempt in range(3):
        try:
            # Some sites reject HEAD. Follow redirects and close without reading large PDFs.
            with urlopen(Request(url, headers=headers), timeout=15):
                return None
        except HTTPError as exc:
            exc.close()
            if exc.code < 500 and exc.code not in {408, 429}:
                return str(exc)
            error = str(exc)
        except (OSError, HTTPException, ValueError) as exc:
            error = str(exc)
        if attempt < 2:
            time.sleep(2 ** (attempt + 1))
    return error


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--external", action="store_true", help="Request external URLs instead of checking local files.")
    external = parser.parse_args().external
    files = set(subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT).decode().split("\0")[:-1])
    if "README.md" not in files:
        raise SystemExit("Missing tracked README.md")
    modules = json.loads((ROOT / "verification/lean.json").read_text(encoding="utf-8"))["declaration_modules"]
    headings, links = {}, {}
    for name in sorted(files):
        if name.endswith(".md"):
            headings[name], links[name] = read_markdown(ROOT / name)
    for name in ("CITATION.cff", "LICENSE"):
        lines = (ROOT / name).read_text(encoding="utf-8").splitlines()
        links[name] = [(n, "", url) for n, line in enumerate(lines, 1)
                       for url in re.findall(r'https?://[^\s"]+', line)]

    errors, destinations = [], defaultdict(list)
    local = 0
    for name, entries in links.items():
        for line, label, href in entries:
            source = f"{name}:{line}"
            try:
                url = urlsplit(href)
            except ValueError as exc:
                errors.append(f"{source}: {href} ({exc})")
                continue
            if url.scheme in {"http", "https"} and url.hostname:
                destinations[url._replace(fragment="").geturl()].append(source)
            elif not external and url.scheme != "mailto":
                local += 1
                if not href or url.scheme or url.netloc:
                    problem = "invalid destination"
                else:
                    problem = local_error(name, label, url, files, headings, modules)
                if problem:
                    errors.append(f"{source}: {href} ({problem})")
    if external:
        with ThreadPoolExecutor(max_workers=4) as pool:
            for url, problem in zip(destinations, pool.map(http_error, destinations)):
                if problem:
                    errors.append(f"{', '.join(destinations[url])}: {url} ({problem})")
        print(f"Checked {len(destinations)} distinct external URLs.")
    else:
        print(f"Checked {local} local links, including Markdown headings and Lean source lines.")
    if errors:
        raise SystemExit("\n".join(errors))


if __name__ == "__main__":
    main()
