#!/usr/bin/env python3
"""Build the flat Lean module graph. Only the Python standard library is needed."""
import argparse
import concurrent.futures as jobs
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
LEAN_REV = "8c9756b28d64dab099da31a4c09229a9e6a2ef35"
YM_REV = "c1bb5a5566b2bad9d593980d470439f815895317"
MATHLIB_REV = "81a5d257c8e410db227a6665ed08f64fea08e997"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FLAGS = ["-j2", "-M12000", "-DwarningAsError=true"]
IMPORT = re.compile(r"^import ([^\s]+)", re.M)
REPORT = re.compile(r"^'([^\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms$)", re.M)
DIAGNOSTIC = re.compile(r"warning:|error:|error\(|PANIC|backtrace:|sorryAx")


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inventory(strict):
    paths = [ROOT / "YMCS.lean", *sorted((ROOT / "Lean").rglob("*.lean"))]
    tests = sorted((ROOT / "Tests").rglob("*.lean"))
    modules = {p.stem: p for p in paths}
    require(len({p.stem.casefold() for p in paths+tests}) == len(paths+tests), "Module name collision")
    hashes = {str(p.relative_to(ROOT)): sha(p) for p in paths+tests}
    if strict:
        lines = (ROOT / "proofs.sha256").read_text().splitlines()
        pinned = {name: h for h, name in (line.split("  ", 1) for line in lines)}
        diff = sorted(set(pinned.items()) ^ set(hashes.items()))
        require(len(lines) == len(pinned) and not diff, f"Source inventory differs: {diff[:3]}")
    deps, external = {}, set()
    for name, path in modules.items():
        text = path.read_text()
        imports = set(IMPORT.findall(text))
        require(name.isidentifier(), f"Invalid flat module name: {name}")
        require(not re.search(r"^(?:axiom |unsafe |#eval |run_cmd )|\b(?:sorryAx|sorry)\b", text, re.M),
                f"Unexpected placeholder, axiom or executable command in {name}")
        deps[name] = sorted(imports & modules.keys())
        external.update(imports - modules.keys())
    unknown = {m for m in external if not m.startswith(("Mathlib.", "YM.Next.FREE_KERNELS."))}
    require(not unknown, f"Unresolved imports: {sorted(unknown)[:6]}")
    order = list(graphlib.TopologicalSorter(deps).static_order())
    needed = {"YMCS"}
    for m in reversed(order):
        if m in needed:
            needed.update(deps[m])
    require(set(modules) == needed, f"Unreachable from YMCS.lean: {sorted(modules.keys()-needed)[:6]}")
    print(f"Inventory: {len(paths)-1} proof modules, one root, {len(tests)} Lean checks, "
          f"{len(external)} direct library imports", flush=True)
    return modules, deps, order, external, hashes


def revision(directory):
    return subprocess.check_output(["git", "-c", f"safe.directory={directory.resolve()}",
                                    "-C", str(directory), "rev-parse", "HEAD"], text=True).strip()


def environment(ym, lean, external, names):
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    require(LEAN_REV[:12] in version and "4.32.0" in version, f"Wrong Lean version: {version}")
    require(ym.is_dir() and (ym / ".lake").is_dir(), "Set YM_DIR to the built OpenAI-YM lean directory")
    lake = ym / ".lake"
    require(revision(ym.parent) == YM_REV, "Unexpected OpenAI-YM revision")
    require(revision(lake / "packages/mathlib") == MATHLIB_REV, "Unexpected Mathlib revision")
    libs = [lake / "build/lib/lean", *sorted((lake / "packages").glob("*/.lake/build/lib/lean"))]
    for m in external:
        require(any((d / (m.replace(".", "/")+".olean")).is_file() for d in libs),
                f"Missing external library module {m}")
    for directory in libs:
        bad = {f.stem for f in directory.glob("*.olean")} & names
        require(not bad, f"Local modules shadow external imports: {bad}")
    print(version, flush=True)
    return libs, version


def keys(version, modules, deps, order, hashes):
    fingerprints = {}
    header = [version, YM_REV, MATHLIB_REV, FLAGS]
    for m in order:
        parts = [header, m, hashes[str(modules[m].relative_to(ROOT))],
                 [fingerprints[d] for d in deps[m]]]
        fingerprints[m] = hashlib.sha256(json.dumps(parts).encode()).hexdigest()
    return fingerprints


def check_axioms(src, output):
    expected = re.findall(r"^#print axioms (\S+)", src, re.M)
    got = REPORT.findall(output)
    require(len(got) == len(expected), f"Expected {len(expected)} axiom reports, got {len(got)}")
    for short, (full, axioms) in zip(expected, got):
        require(full == short or full.endswith("."+short), f"Expected {short}, received {full}")
        extra = set(re.split(r",\s*", axioms)) - ALLOWED - {""}
        require(not extra, f"Unexpected axioms of {full}: {extra}")
    return len(got)


def schedule(deps, wanted, workers, run):
    """Use one object store. Start a child only after its dependencies are available."""
    todo = graphlib.TopologicalSorter({m: set(deps[m]) & wanted for m in sorted(wanted)})
    todo.prepare()
    with jobs.ThreadPoolExecutor(max_workers=workers) as pool:
        live = {}
        try:
            while todo.is_active():
                for m in todo.get_ready():
                    live[pool.submit(run, m)] = m
                for job in jobs.wait(live, return_when=jobs.FIRST_COMPLETED).done:
                    job.result()
                    todo.done(live.pop(job))
        finally:
            for job in live:
                job.cancel()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", choices=["inventory", "snapshot", "build", "check", "replay"])
    ap.add_argument("--ym", default=os.getenv("YM_DIR"))
    ap.add_argument("--lean", default=os.getenv("LEAN", "lean"))
    ap.add_argument("--jobs", type=int, default=1)
    ap.add_argument("--out", type=Path, default=ROOT / ".build")
    ap.add_argument("--refresh", action="store_true", help="Re-elaborate all release targets")
    ap.add_argument("--core-tests", action="store_true", help="Run the 158 original audit and replay files")
    args = ap.parse_args()
    modules, deps, order, external, hashes = inventory(args.action not in ("build", "snapshot"))
    if args.action == "snapshot":
        (ROOT / "proofs.sha256").write_text("".join(
            f"{h}  {name}\n" for name, h in sorted(hashes.items())))
        print("Updated proofs.sha256. Review the diff and run make check.")
        return
    if args.action == "inventory":
        return
    require(args.ym and args.jobs >= 1, "Provide --ym or YM_DIR, and at least one worker")
    out = args.out.resolve()
    obj, logs = out / "objects", out / "logs"
    for p in (obj, logs):
        p.mkdir(parents=True, exist_ok=True)
    lean = shutil.which(args.lean)
    require(lean, "Lean executable missing. Set LEAN or supply --lean")
    libs, version = environment(Path(args.ym).resolve(), lean, external, set(modules))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [obj, *libs])),
               ELAN_TOOLCHAIN=(ROOT/"lean-toolchain").read_text().strip(), LEAN_NUM_THREADS="2")
    fingerprints = keys(version, modules, deps, order, hashes)
    stamp = out / "stamps.json"
    old = json.loads(stamp.read_text()) if stamp.is_file() else {}
    current = {}
    stale = {p.stem for p in obj.glob("*.olean")} - set(modules)
    require(not stale, f"Unknown objects in {obj}. Select a fresh --out directory: {sorted(stale)[:4]}")
    targets = list(dict.fromkeys(deps["YMCS"]+(ROOT/"Tests/targets.txt").read_text().split()))
    require(set(targets) <= modules.keys(), "Unknown verification target")
    force = set(targets) | {"YMCS"} if args.refresh else set()
    for m in order:
        artifact = obj / (m+".olean")
        if m not in force and m in old and old[m][0] == fingerprints[m] and artifact.is_file():
            if old[m][1] == sha(artifact):
                current[m] = old[m]
    needed = set(modules)-current.keys()
    print(f"Using {len(current)} cached objects. Building {len(needed)} modules.", flush=True)

    def run(name, source, compile_obj=False):
        require(shutil.disk_usage(out).free > 10 * 2**30, "Less than 10 GiB of free disk space")
        log = logs/(name+".log")
        with tempfile.TemporaryDirectory(dir=out, prefix="lean-") as tmp:
            path = Path(tmp)/(name+".lean")
            path.write_text(source)
            cmd = [lean, *FLAGS]
            if compile_obj:
                cmd.extend(["-o", name+".olean"])
            with log.open("w") as stream:
                status = subprocess.run(cmd+[path.name], env=env, cwd=tmp, stdout=stream,
                                        stderr=subprocess.STDOUT).returncode
            output = log.read_text()
            require(not status and not DIAGNOSTIC.search(output), f"Failed {name} in {log}\n{output[-1200:]}")
            count = check_axioms(source, output)
            if compile_obj:
                result = obj/(name+".olean")
                (Path(tmp)/result.name).replace(result)
                current[name] = [fingerprints[name], sha(result)]
                print("built", name, count, flush=True)
            return output

    def compile_module(m):
        if m in needed:
            run(m, modules[m].read_text(), True)

    try:
        schedule(deps, set(modules), args.jobs, compile_module)
    finally:
        partial = stamp.with_suffix(".tmp")
        partial.write_text(json.dumps(current, sort_keys=True))
        partial.replace(stamp)
    if args.action != "build":
        code = (ROOT/"Tests/Results.lean").read_text()
        out_text = run("Results", code)
        print("Joint named axiom checks:", check_axioms(code, out_text), flush=True)
        signatures = (ROOT/"Tests/Signatures.lean").read_text()
        run("Signatures", signatures)
        baseline = (ROOT/"Tests/signatures.sha256").read_text().split()[0]
        require(sha(logs/"Signatures.log") == baseline, "Signature change. Inspect Signatures.log")
        print("Matching extension signatures:", signatures.count("#check "), flush=True)
        replays = [m for m in order if m != "YMCS"] if args.action == "replay" else targets
        chunks = [replays[i:i+6] for i in range(0, len(replays), 6)]

        def replay(pair):
            i, batch = pair
            lines = ["import LeanChecker", "open Lean", "#eval do"]
            for m in batch:
                lines += [f"  replayFromImports {chr(96)}{m}", f'  IO.println "replayed {m}"']
            output = run(f"CheckReplay{i}", "\n".join(lines)+"\n")
            require(output.splitlines() == ["replayed "+m for m in batch], f"Incomplete replay {i}")
            print(f"replay {i+1}/{len(chunks)}: {' '.join(batch)}", flush=True)

        with jobs.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(replay, enumerate(chunks)))
        print(f"LeanChecker replays: {len(replays)}", flush=True)
    if args.core_tests:
        def core_check(path):
            source = path.read_text()
            result = run(path.stem, source)
            for m in re.findall(r"replayFromImports \x60(\w+)", source):
                require("replayed "+m in result.splitlines(), "Missing replay "+m)
            print("checked", path.stem, flush=True)
        checks = sorted((ROOT/"Tests/Continuum").glob("*.lean"))
        require(len(checks) == 158, "Expected the 158 original continuum checks")
        with jobs.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            list(pool.map(core_check, checks))
    require(all(sha(ROOT/name) == h for name, h in hashes.items()), "Sources changed during verification")
    print(f"PASS {args.action}: {len(current)} objects, {len(needed)} fresh compilations", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, RuntimeError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
