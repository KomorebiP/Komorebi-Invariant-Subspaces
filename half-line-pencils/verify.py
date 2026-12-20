"""Run with lake env python verify.py after fetching the pinned mathlib cache."""
from pathlib import Path
import hashlib, os, subprocess, sys, tempfile, time

base = Path(__file__).resolve().parent
mods = ["Resolvent", "Spectral", "Branches", "Pencil", "HalfSpaces",
        "Multiplicity", "Localization", "Assembly", "Similarity", "Placement", "Schedule", "Jets", "Divisor", "Scalar", "Shift", "Realization", "Gauge", "Pairing", "Reduction", "Descent", "Endpoint", "Separation", "Splitting", "TailWeights", "Orbit", "BlockRatio", "MatchingSpace", "BlockAction", "ShiftCyclic", "MatchingEndpoint", "PowerTests", "ChartTests", "ConjugatedPowers", "NormalizedTests", "FlagRecovery", "RowCorrection", "ProvisionalRows", "GradedJets", "ReciprocalProduct", "LogUpdate", "Prolongation", "InterpolatedRows", "CoupledPowers", "CutEstimates", "CutLimit", "InterpolationStep", "FirstCoupling", "KrylovCoupling", "OrbitSchedule", "PrefixCancellation", "DiagonalBounds", "UniformTails", "DiskFactors", "PrefixBounds", "CutPowers", "CutTranspose", "PhysicalTails", "InverseFormula", "BoundedInverse", "ComparisonIdentity", "ComparisonTail", "RowTransport", "PhysicalStep", "BlockEndpoints", "BridgeEstimate", "FiniteBlocks", "OuterShift", "SignedDiagonal", "PowerEstimate", "StageEstimates", "SequenceBlocks", "SchurBounds", "PhysicalEstimates", "AdmissibleRows", "FrameCoordinates", "PhysicalBasis", "NextModel", "BoundaryShift", "CoordinatesIdentity", "PhysicalSchedule", "PhysicalRun", "RowTranspose", "MatrixEntries", "RestrictedEntries", "TriangularBlocks", "FlagProducts", "FirstRecovery", "LastRecovery", "PhysicalTests", "SeparationStep", "PolynomialBudget", "PowerBudget", "AdaptiveStage", "LaterErrors", "AdaptiveRun", "BoundedModel", "CompressedPowers", "RepeatedOperators", "SignedOperators", "SequenceGrowth", "ModelMoments", "RowGrowth", "MomentMatching", "CellOrder", "DyadicCells", "CopiedFunction", "DensityVectors", "CellIntegrals", "DensitySteps", "DensityLimit", "CutPairing", "CellAverages", "LiftedMoments", "IntegralTranspose", "DensitySeed", "NonzeroDensity", "IntegralRun", "CutRefinement", "StepLimits", "StepDensity", "DenseRange", "StepOperators", "LebesgueLimits", "LiftPowers", "SharpGaps", "SparseLifts", "LebesgueRows", "LebesgueStages", "SeparationEstimates", "StepPolynomials", "LeafPayoff", "RetainedSlots", "PolynomialDescent", "GainInduction", "VisibleBlocks", "ReferenceSteps", "UnitSteps", "PositiveStep", "LebesgueCyclic", "HalfLineScalar", "SpectrumAtZero", "HalfLineSpectrum", "SlotMatching", "SplitPair", "MatchedCosts", "JointDescent", "ReverseVisibility", "ReverseGain", "BothLimits", "StepDuality", "CommonDomain", "EndpointGraph", "CoreMoves", "CommonAlignment", "PairedConstruction", "PencilTransfer", "MatchedBox", "JointPayoff", "ClippedLoss", "VisibilityCriterion", "GridSamples", "Averaging", "GridPairing", "BoundedWitness", "SumWitness", "EndpointActions", "ExactSpaces", "LiftAlgebra", "SpatialCuts", "Pasting", "PairConvergence", "MeanProjection", "TilePermutation", "MatchingIntegral", "AveragingError", "SpaceSeparation", "SimultaneousOrbits", "ExcessTests", "DualVisibility", "DualWitness", "OrderContinuity", "NormSamples", "NormPayoffs", "NormSeparation", "NormOrbits", "SimultaneousPencil", "IndicatorMasks", "LebesgueModel", "LebesgueCuts", "IntegralPair", "OrderDensity", "SmallIntervals", "LebesgueOrder", "HalfLineTheorem", "IntegralCore", "HighValues", "AssociateSum", "AssociateCuts", "AssociateLimits", "AssociateTransfer", "ReverseResidual", "IntegralSampling", "IntegralSeparation", "IntegralOrbits", "CoreFunctionals", "IntegralAssociate", "CommonRoots", "ScaleAction", "CommonActions", "PhaseAction", "AssociateNorm", "DualEndpoint", "EndpointPencils", "ScaleTheorem", "HalfLinePencils", "WeightedHilbert", "HilbertBound", "WeightedDensity", "InfinityPairing", "InfinityDual", "LebesgueGraph", "SumFunctions", "DistributionLevels", "RearrangedModulus", "ExcessIntegral", "AreaBounds", "Clipping", "OptimalDecomposition", "FunctionalIdentity", "SymmetricSpaces", "SymmetricCoordinates", "FullSymmetry", "InfinityModel", "OneModel", "EndpointIdentities", "RearrangementTheorem"]

def run(args, cwd):
    print("+", " ".join(args), flush=True)
    for attempt in range(6):
        proc = subprocess.run(args, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        result = proc.stdout.decode("utf-8", "replace").rstrip()
        if proc.returncode == 0:
            if result:
                print(result, flush=True)
            return result
        retry = any(err in result.lower() for err in
                    ["failed to read file", "failed to map", "out of memory"])
        if not retry or attempt == 5:
            print(result, flush=True)
            sys.exit(proc.returncode or 1)
        print("Dependency read or memory error, retrying the same command.", flush=True)
        time.sleep(5)

with tempfile.TemporaryDirectory(prefix="pencil-") as out:
    os.environ["LEAN_PATH"] = out + os.pathsep + os.environ.get("LEAN_PATH", "")
    run(["lean", "--version"], base)
    for name in mods:
        src = base / "lean" / (name+".lean")
        print(src.name, hashlib.sha256(src.read_bytes()).hexdigest(), flush=True)
        run(["lean", "-j1", "-o", str(Path(out) / (name+".olean")), src.name], src.parent)
    audit = run(["lean", "-j1", "KernelAudit.lean"], base)
    if ("Module " + ", ".join(mods)) not in audit.splitlines():
        raise SystemExit("The replay did not cover the expected modules.")
    if "All local mathematical declarations replayed and found in the kernel environment." not in audit:
        raise SystemExit("Missing confirmation of kernel replay.")
    print("Source compilation and kernel replay succeeded.")
