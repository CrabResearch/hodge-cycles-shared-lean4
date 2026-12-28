#!/usr/bin/env python3
"""Pack built Lean .olean/.ilean caches for GitHub Release distribution."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import zipfile


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--root", type=Path, default=Path(__file__).resolve().parent.parent)
    p.add_argument("--out-dir", type=Path, required=True)
    p.add_argument("--libs", nargs="+", required=True)
    p.add_argument("--tag", required=True)
    args = p.parse_args()

    root = args.root.resolve()
    args.out_dir.mkdir(parents=True, exist_ok=True)
    build_lean = root / ".lake" / "build" / "lib" / "lean"
    if not build_lean.is_dir():
        print(f"ERROR: missing {build_lean}", file=sys.stderr)
        return 2

    zip_path = args.out_dir / "proof-cache.zip"
    entries: list[dict[str, object]] = []
    with zipfile.ZipFile(zip_path, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=6) as zf:
        for lib in args.libs:
            candidates: list[Path] = []
            top_dir = build_lean / lib
            if top_dir.is_dir():
                candidates.extend(sorted(p for p in top_dir.rglob("*") if p.is_file() and p.suffix in (".olean", ".ilean", ".hash", ".trace")))
            for ext in (".olean", ".ilean", ".hash", ".trace"):
                top_file = build_lean / f"{lib}{ext}"
                if top_file.is_file():
                    candidates.append(top_file)
            for f in candidates:
                rel = f.relative_to(root).as_posix()
                zf.write(f, arcname=rel)
                entries.append({"path": rel, "size": f.stat().st_size, "sha256": sha256_file(f)})

    zip_sha = sha256_file(zip_path)
    manifest = {
        "schema": 1,
        "tag": args.tag,
        "libs": args.libs,
        "toolchain": (root / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "archive": zip_path.name,
        "archive_size": zip_path.stat().st_size,
        "archive_sha256": zip_sha,
        "file_count": len(entries),
        "files": entries,
    }
    manifest_path = args.out_dir / "proof-cache-manifest.json"
    manifest_path.write_text(json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
    (args.out_dir / "proof-cache.zip.sha256").write_text(f"{zip_sha}  {zip_path.name}\n", encoding="utf-8")
    print(f"Packed {len(entries)} files ({zip_path.stat().st_size} bytes) -> {zip_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
