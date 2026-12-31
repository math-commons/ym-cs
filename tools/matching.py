"""Elaborate and replay the standalone fixed-cube comparison modules."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from build import DIAGNOSTIC, FLAGS, ROOT, check_axioms, environment, require, sha

MODULES = (
    # Fixed-cube comparison and Gaussian reduction
    "FixedCubeMatching", "WickPartition", "CommonCurl", "LaplacianShell", "CurlConvolution",
    "WickMatrices", "WickClosure", "PathInputs",
    # Gaussian moments and their initial matrices
    "WickGram", "WickAffine", "WickShift", "WickEvaluation", "WickCarry", "WickLaws",
    "WickHistory", "WickRescale", "WickMemory", "WickRoll", "IntegratedHistory",
    "OrderedCurl", "WilsonMatrix", "CloverMatrix", "BareHistory",
    # Spatial estimates and the path sum
    "PeriodicShell", "PeriodicBump", "PeriodicMoment", "CovarianceSum",
    "PeriodicContraction", "ScaleRatios", "DirectFactor", "MutualFactor", "LeafDistance",
    "SparseTrace", "TrianglePrice", "PathCovariance", "WilsonSpatial", "SpatialSignature",
    # Green section, Wilson kernel and strict parity
    "CurlSection", "WilsonColumns", "WilsonConvolution", "SquareGreen", "FoldedModes",
    "GreenBands", "GreenRange", "BandWeight", "BandVolume", "GreenDecay", "PeriodicWalk",
    "DiracEntryDecay", "VertexPatch", "VertexBounds", "BubbleLocality", "BubbleTrace",
    "HessianConvolution", "PhaseDecay", "PhaseHolder", "WilsonRegularity", "ContinuumParity",
    # Slope of the determinant
    "ScaleJacobian", "ScaleFlux", "ScaleInvariant", "FoldPeriod", "EightCorners",
    "RadialPrimitive", "RadialProfile", "CornerDensity", "CornerZoom", "CornerMajorant",
    "WilsonSlopeValue",
    # Centered model and continuum coefficient
    "FoldFrequencies", "FrequencyTiles", "TileCover", "PlanarScaling", "RootScaling",
    "PeriodLimit", "PlanarLines", "ScreenedBound", "PlanarAmplitudes", "PlanarEnvelope",
    "PlanarIntegral", "CenteredSums", "CenteredValue", "ContinuumSignature",
    "PhysicalParity", "BareRatioCheck",
)


def main():
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    require(lean and os.getenv("YM_DIR"), "Run make matching-example with LEAN and YM_DIR set")
    lean = os.path.abspath(lean)
    libs, _ = environment(Path(os.environ["YM_DIR"]).resolve(), lean, set(), set(MODULES))
    objs = ROOT / ".build/objects"
    for name in MODULES:
        require(not (objs/(name+".olean")).exists(), f"Example shadows library module {name}")
    logs = ROOT / ".build/logs"
    logs.mkdir(exist_ok=True, parents=True)
    sources = [ROOT / "docs/continuum" / (name+".lean") for name in MODULES]
    require(len(MODULES) == len(set(MODULES)), "Duplicate matching module")
    require(set(sources) == set((ROOT / "docs/continuum").glob("*.lean")),
            "The standalone module list disagrees with docs/continuum")
    before = [sha(f) for f in sources]
    with tempfile.TemporaryDirectory(dir=ROOT / ".build", prefix="matching-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [tmp, objs, *libs])),
                   ELAN_TOOLCHAIN=(ROOT/"lean-toolchain").read_text().strip(), LEAN_NUM_THREADS="2")

        def run(name, source, *options):
            require(shutil.disk_usage(tmp).free > 10 * 2**30, "Less than 10 GiB of free disk space")
            filename = name+".lean"
            (Path(tmp)/filename).write_text(source)
            log = logs/(name+".log")
            with log.open("w") as stream:
                proc = subprocess.run([lean, *FLAGS, *options, filename], env=env, cwd=tmp,
                                      stdout=stream, stderr=subprocess.STDOUT)
            output = log.read_text()
            require(not proc.returncode and not DIAGNOSTIC.search(output),
                    f"Failed {name} in {log}\n{output[-1200:]}")
            return output

        reports = 0
        for path in sources:
            source = path.read_text()
            output = run(path.stem, source, "-o", path.stem+".olean")
            count = check_axioms(source, output)
            require(count, f"Missing named axiom checks for {path.stem}")
            reports += count
            print(f"checked {path.stem}, {count} axiom reports", flush=True)
        for name in MODULES:
            source = ("import LeanChecker\nopen Lean\n#eval do\n"
                      f'  replayFromImports {chr(96)}{name}\n  IO.println "replayed {name}"\n')
            output = run("Replay"+name, source)
            require(output.splitlines() == ["replayed "+name], f"Incomplete replay {name}")
            print(output.strip(), flush=True)
    require(before == [sha(f) for f in sources], "Example sources changed during verification")
    print(f"PASS matching: {len(MODULES)} modules, {reports} named axiom reports")


if __name__ == "__main__":
    main()
