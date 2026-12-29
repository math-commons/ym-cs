#!/usr/bin/env python3
"""Additional checks of the complete local library, excluding external packages."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build import DIAGNOSTIC, FLAGS, IMPORT, ROOT, environment, inventory, keys, require, sha


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=["audit", "kernel"])
    cli.add_argument("--ym", default=os.environ.get("YM_DIR"))
    cli.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    cli.add_argument("--out", type=Path, default=ROOT / ".build")
    args = cli.parse_args()
    modules, deps, order, external, hashes = inventory(True)
    require(args.ym, "Supply YM_DIR or --ym")
    lean = shutil.which(args.lean)
    require(lean, "Lean executable missing. Set LEAN or supply --lean")
    libs, version = environment(Path(args.ym).resolve(), lean, external, set(modules))
    out = args.out.resolve()
    objects = out/"objects"
    stamp = out/"stamps.json"
    require(stamp.is_file(), "Run make build first")
    expected = json.loads(stamp.read_text())
    fingerprints = keys(version, modules, deps, order, hashes)
    require({p.stem for p in objects.glob("*.olean")} == set(modules), "Wrong object inventory")
    for m in order:
        require(expected.get(m) == [fingerprints[m], sha(objects/(m+".olean"))],
                f"Stale or unrecognized object for {m}. Run make build first")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [objects, *libs])),
               ELAN_TOOLCHAIN=(ROOT/"lean-toolchain").read_text().strip(), LEAN_NUM_THREADS="2")
    name = "AuditLibrary" if args.mode == "audit" else "ReplayLibrary"
    log = out/"logs"/(name+".log")
    with tempfile.TemporaryDirectory(dir=out, prefix="library-") as folder:
        home = Path(folder)
        program = name+".lean"
        (home/program).write_bytes((ROOT/"tools"/program).read_bytes())
        (home/"library.txt").write_text("".join(
            " ".join([m, *IMPORT.findall(modules[m].read_text())])+"\n" for m in order))
        (home/"external.txt").write_text("".join(m+"\n" for m in sorted(external)))
        with log.open("w") as fp:
            status = subprocess.run([lean, *FLAGS, program], cwd=home, env=env,
                                    stderr=subprocess.STDOUT, stdout=fp).returncode
    output = log.read_text()
    print(output[-1200:], end="")
    require(status == 0 and not DIAGNOSTIC.search(output) and
            f"PASS {len(order)} modules," in output, f"Check failed, inspect {log}")
    require(all(sha(ROOT/n) == h for n,h in hashes.items()), "Sources changed during check")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
