"""Check the extraction manifest and the exact packaged bytes with Python 3."""
from hashlib import sha256
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
data = json.loads((root / "sources.json").read_text())
seen = set()
for row in data["files"] + data["local_files"]:
    name = row.get("path") or row["module"].replace(".", "/") + ".lean"
    if name in seen or sha256((root / name).read_bytes()).hexdigest() != row["packaged_sha256"]:
        raise SystemExit(f"Duplicate or changed file: {name}")
    seen.add(name)
for directory in ("Checks", "OpenRecursion", "Certificates", "math/OpenRecursionMath", "extras/math001"):
    for file in (root / directory).rglob("*.lean"):
        rel = file.relative_to(root).as_posix()
        if rel not in seen:
            raise SystemExit(f"Missing provenance: {rel}")
print(f"Verified {len(data['files'])} files from {data['commit']} "
      f"and {len(data['local_files'])} local files")
