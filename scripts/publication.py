"""Check and package the standalone fixed-denominator manuscript locally."""

import argparse
from gzip import GzipFile
from hashlib import sha256
from io import BytesIO
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile


ROOT = Path(__file__).resolve().parents[1]
EPOCH = 1797206400
NAME = "uniform-mean"
SOURCE = ROOT / "paper" / (NAME + ".tex")
SUPPLEMENT = (
    "verification/README.md", "verification/lean-toolchain",
    "verification/lakefile.toml", "verification/lake-manifest.json",
    "verification/PierceWords.lean",
    "verification/PierceIndependent.lean",
    "verification/PierceShort.lean",
    "verification/PierceStatements.lean",
    "verification/PierceMean.lean",
    "verification/PierceInterior.lean",
    "verification/PierceDirect.lean",
    "verification/PierceSubgrid.lean",
    "verification/PierceDivisors.lean",
    "verification/PierceHarmonic.lean",
    "verification/PierceInversion.lean",
    "verification/PierceWeights.lean",
    "verification/PierceIntervals.lean",
    "verification/PierceRun.lean",
    "verification/PierceOmissions.lean",
    "verification/PierceAtoms.lean",
    "verification/PierceRetain.lean",
    "verification/PierceComplex.lean",
    "verification/PierceTilt.lean",
    "verification/PierceBudget.lean",
    "verification/PierceFixed.lean",
    "verification/PierceCounts.lean",
    "verification/PierceLocal.lean",
    "verification/PierceScales.lean",
    "verification/PierceCombine.lean",
    "verification/PierceCoordinates.lean",
    "verification/PierceDigitMap.lean",
    "verification/PierceBasis.lean",
    "verification/PierceIsometry.lean",
    "verification/PierceWordMap.lean",
    "verification/PierceRecords.lean",
    "verification/PierceExtract.lean",
    "verification/PierceInventory.lean",
    "verification/PierceRanks.lean",
    "verification/PierceTokens.lean",
    "verification/PierceForward.lean",
    "verification/PierceLift.lean",
    "verification/PierceBackward.lean",
    "verification/PiercePeriods.lean",
    "verification/PierceInitialNorm.lean",
    "verification/PierceEarly.lean",
    "verification/PierceEuler.lean",
    "verification/PierceOmega.lean",
    "verification/PierceLargePrimes.lean",
    "verification/PierceRegular.lean",
    "verification/PierceSeparation.lean",
    "verification/PierceRows.lean",
    "verification/PierceRouted.lean",
    "verification/PierceScale.lean",
    "verification/PiercePacket.lean",
    "verification/PiercePacketSum.lean",
    "verification/PierceTarget.lean",
    "verification/PierceSliceSum.lean",
    "verification/PiercePrices.lean",
    "verification/PiercePrior.lean",
    "verification/PierceLast.lean",
    "verification/PierceLeads.lean",
    "verification/PierceDistinct.lean",
    "verification/PierceMoments.lean",
    "verification/PierceLevel.lean",
    "verification/PierceAttenuation.lean",
    "verification/PierceSpectral.lean",
    "verification/PierceAlphabet.lean",
    "verification/PierceBlocks.lean",
    "verification/PiercePath.lean",
    "verification/PierceColumns.lean",
    "verification/PierceSigns.lean",
    "verification/PierceMask.lean",
    "verification/PierceLocalMean.lean",
    "verification/PierceSmooth.lean",
    "verification/PierceAbel.lean",
    "verification/PierceLines.lean",
    "verification/PierceLineBounds.lean",
    "verification/PierceSieve.lean",
    "verification/PierceSlots.lean",
    "verification/PierceShare.lean",
    "verification/PierceAdmit.lean",
    "verification/PierceReindex.lean",
    "verification/PierceUnitSum.lean",
    "verification/PierceIdeal.lean",
    "verification/PierceRestrict.lean",
    "verification/PierceMatrix.lean",
    "verification/PierceModel.lean",
    "verification/PierceBinError.lean",
    "verification/PierceReject.lean",
    "verification/PierceSignal.lean",
    "verification/PierceIdealRun.lean",
    "verification/PierceMajor.lean",
    "verification/PierceMajorPrimes.lean",
    "verification/PierceProfile.lean",
    "verification/PierceProduct.lean",
    "verification/PiercePristine.lean",
    "verification/PiercePerturb.lean",
    "verification/PierceAggregate.lean",
    "verification/PierceEdges.lean",
    "verification/PierceWindow.lean",
    "verification/PierceMove.lean",
    "verification/PierceFrame.lean",
    "verification/PierceLowRun.lean",
    "verification/PierceNarrow.lean",
    "verification/PierceExit.lean",
    "verification/PiercePeak.lean",
    "verification/PierceLayer.lean",
    "verification/PierceSplitRun.lean",
    "verification/PiercePaths.lean",
    "verification/PierceConditions.lean",
    "verification/PierceOffDiag.lean",
    "verification/PierceSelected.lean",
    "verification/PierceBlend.lean",
    "verification/PierceRange.lean",
    "verification/PierceEqual.lean",
    "verification/PierceGap.lean",
    "verification/PiercePrepare.lean",
    "verification/PierceDeparture.lean",
    "verification/PierceExpel.lean",
    "verification/PierceTotalFee.lean",
    "verification/PierceIterate.lean",
    "verification/PierceRunCost.lean",
    "verification/PiercePointRun.lean",
    "verification/PierceBundle.lean",
    "verification/PierceGates.lean",
    "verification/PiercePaint.lean",
    "verification/PierceSparse.lean",
    "verification/PierceLastWord.lean",
    "verification/PierceExactRun.lean",
    "verification/PiercePositive.lean",
    "verification/PierceCenter.lean",
    "verification/PierceSeed.lean",
    "verification/PierceJoined.lean",
    "verification/PierceJointCost.lean",
    "verification/PierceBegin.lean",
    "verification/PierceRestart.lean",
    "verification/PierceDifference.lean",
    "verification/PierceTotals.lean",
    "verification/PierceJunction.lean",
    "verification/PierceFinishPair.lean",
    "verification/PierceTiling.lean",
    "verification/PierceMesh.lean",
    "verification/PierceTileCells.lean",
    "verification/PierceClean.lean",
    "verification/PierceBadDigits.lean",
    "verification/PierceMulti.lean",
    "verification/PierceRare.lean",
    "verification/PierceCleanLoss.lean",
    "verification/PierceLater.lean",
    "verification/PierceLaterEst.lean",
    "verification/PierceBinCut.lean",
    "verification/PierceScore.lean",
    "verification/PierceOrdinary.lean",
    "verification/PierceTolls.lean",
    "verification/PierceCargo.lean",
    "verification/PiercePartition.lean",
    "verification/PierceEarliest.lean",
    "verification/PierceCutCounts.lean",
    "verification/PierceSaving.lean",
    "verification/PierceOneRange.lean",
    "verification/PierceTauMean.lean",
    "verification/PierceSeedCost.lean",
    "verification/PierceExtendCost.lean",
    "verification/PierceHead.lean",
    "verification/PierceMultiscale.lean",
    "verification/PierceFirstGroup.lean",
    "verification/PierceFirst.lean",
    "verification/PierceTheorems.lean",
    "verification/PierceTransport.lean",
    "verification/PierceMatch.lean",
    "verification/PierceGridCoupling.lean",
    "verification/PierceCellTail.lean",
    "verification/PierceSimultaneous.lean",
    "verification/PierceCharacteristic.lean",
    "verification/PierceBernoulli.lean",
    "verification/PierceGaussianExponent.lean",
    "verification/PierceCharLimit.lean",
    "verification/PierceNormal.lean",
    "verification/PierceTailScales.lean",
    "verification/PierceDisjoint.lean",
    "verification/PierceWordEscape.lean",
    "verification/PierceOverlap.lean",
    "verification/PierceExpansion.lean",
    "verification/PierceRealTrace.lean",
    "verification/PierceRealLaw.lean",
    "verification/verify.py", "verification/Axioms.lean",
    "verification/PierceResidues.lean", "verification/PierceGrid.lean",
    "verification/PierceSampling.lean", "verification/PierceEnding.lean",
    "verification/PierceDigits.lean", "verification/PierceLow.lean",
    "verification/PierceInitial.lean", "verification/PierceTransfer.lean",
    "verification/PierceLifts.lean", "verification/PierceFourier.lean",
    "verification/PierceProjection.lean", "verification/PierceSpectrum.lean",
    "verification/PierceOrdered.lean", "verification/PierceRefined.lean",
    "code/uniform_mean.py", "code/test_uniform_mean.py",
    "code/test_uniform_phases.py", "code/test_uniform_initial.py",
    "code/test_uniform_weights.py",
    "data/uniform_mean.json",
)


def run(args, cwd, env=None):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    if result.returncode:
        sys.stderr.write(result.stdout)
        raise SystemExit(f"command failed in {cwd}: {args}")
    return result.stdout


def manuscript(tmp):
    """Rebuild from the single source in isolation and reject layout warnings."""
    shutil.copyfile(SOURCE, tmp / SOURCE.name)
    env = dict(os.environ, SOURCE_DATE_EPOCH=str(EPOCH), FORCE_SOURCE_DATE="1")
    for _ in range(3):
        run(["pdflatex", "-no-shell-escape", "-halt-on-error",
             "-interaction=nonstopmode", SOURCE.name], tmp, env)
    log = (tmp / (NAME + ".log")).read_text(errors="replace")
    issues = [line for line in log.splitlines()
              if re.search(r"Warning|Overfull|Underfull|Missing character|undefined", line)]
    if issues:
        raise SystemExit("\n".join(issues))
    pdf = tmp / (NAME + ".pdf")
    print(next(line for line in log.splitlines() if "Output written" in line))
    return pdf


def lean_checks():
    work = ROOT / "verification"
    log = run(["lake", "build"], work)
    if re.search(r"warning:.*uses .sorry.", log):
        raise SystemExit(log)
    report = run([sys.executable, "-B", "verify.py", "--audit-only"], work)
    print(report.splitlines()[-1])


def archive(path, members):
    """Write fixed timestamps, modes, ownership and member order."""
    with path.open("wb") as out, GzipFile(filename="", mode="wb", fileobj=out,
                                           mtime=0) as gz:
        with tarfile.open(mode="w", fileobj=gz, format=tarfile.USTAR_FORMAT) as tar:
            for name, source in sorted(members.items()):
                data = source.read_bytes()
                info = tarfile.TarInfo(name)
                info.size = len(data)
                info.mtime = EPOCH
                info.mode = 0o644
                tar.addfile(info, BytesIO(data))
    with tarfile.open(path) as tar:
        if tar.getnames() != sorted(members):
            raise SystemExit(f"wrong file list in {path}")
        for name, source in members.items():
            if tar.extractfile(name).read() != source.read_bytes():
                raise SystemExit(f"mismatch for {name} in {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true",
                        help="also build the pinned Lean project and audit axioms")
    parser.add_argument("--verify-pdf", action="store_true",
                        help="require an exact match to the checked-in PDF on this TeX installation")
    parser.add_argument("--out", type=Path, default=ROOT / "build" / NAME)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="pierce-check-") as temp:
        tmp = Path(temp)
        pdf = manuscript(tmp)
        if args.verify_pdf and pdf.read_bytes() != SOURCE.with_suffix(".pdf").read_bytes():
            raise SystemExit("The isolated PDF differs from the checked-in PDF.")
        supplement = {s: ROOT / s for s in SUPPLEMENT}
        if set((ROOT / "verification").glob("*.lean")) != {
                p for p in supplement.values() if p.suffix == ".lean"}:
            raise SystemExit("supplement list differs from the Lean files in verification/")
        for name, source in supplement.items():
            (tmp / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, tmp / name)
        print(run([sys.executable, "-B", "-m", "unittest", "discover", "-s", "code",
                   "-p", "test_uniform*.py"], tmp), end="")
        computed = run([sys.executable, "-B", "code/uniform_mean.py"], tmp)
        if computed.encode() != (tmp / "data/uniform_mean.json").read_bytes():
            raise SystemExit("Recomputed data disagree.")
        if args.lean:
            lean_checks()
        else:
            print("Lean checks skipped. Use --lean to run them.")
        dest = args.out
        dest.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(pdf, dest / pdf.name)
        archive(dest / (NAME + "-source.tar.gz"), {SOURCE.name: SOURCE})
        archive(dest / (NAME + "-supplement.tar.gz"), supplement)
        names = [pdf.name, NAME + "-source.tar.gz", NAME + "-supplement.tar.gz"]
        sums = "".join(f"{sha256((dest / name).read_bytes()).hexdigest()}  {name}\n"
                       for name in names)
        (dest / "SHA256SUMS").write_text(sums)
        print("Wrote", dest)
        print(sums, end="")


if __name__ == "__main__":
    main()
