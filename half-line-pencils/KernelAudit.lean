module
import Lean
import Lean.Replay
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Topology.Algebra.Polynomial

open Lean

/- Inspect the compiled declarations of the new modules, including compiler-generated
helpers. The runner imports only Lean and the external mathlib modules. It checks
that no local name is already present, then replays the declarations with the same kernel
operation as LeanChecker. For the axiom check we visit each local declaration, so it suffices
to collect the transitive axiom sets at all edges crossing into the imports. -/
def audit (env : Environment) (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Expected at least one module name")
  let target := String.intercalate ", " args
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut edges : NameSet := {}
  for mod in args do
    let file ← findOLean mod.toName
    let parts ← readModuleDataParts #[file, OLeanLevel.server.adjustFileName file,
      OLeanLevel.private.adjustFileName file]
    unless parts.size == 3 do throw (IO.userError "Need all module levels")
    let before := decls.size
    -- The public level stores opaque signatures. Audit the definitions after overlay.
    for (part, _) in parts do
      for ci in part.constants do
        if ci.isUnsafe || ci.isPartial then
          throw (IO.userError s!"Non-replayable declaration {ci.name}")
        decls := decls.insert ci.name ci
        for dep in ci.getUsedConstantsAsSet do
          edges := edges.insert dep
    if decls.size == before then throw (IO.userError "Empty module")
    IO.println s!"{mod}: {decls.size - before} local declarations"
  for (name, _) in decls.toList do
    if (env.toKernelEnv.find? name).isSome then
      throw (IO.userError s!"Already present before replay {name}")
  let mut thms := 0
  for (_, ci) in decls do
    if let .axiomInfo _ := ci then
      throw (IO.userError s!"Local axiom {ci.name}")
    if let .thmInfo _ := ci then thms := thms + 1
  unless thms > 0 do throw (IO.userError "Empty module")
  let mut external : Array Name := #[]
  for dep in edges do
    unless decls.contains dep do
      unless env.toKernelEnv.find? dep |>.isSome do
        throw (IO.userError s!"Missing dependency {dep}")
      external := external.push dep
  let scan : CoreM NameSet := do
    let mut found : NameSet := {}
    for dep in external do
      for ax in ← collectAxioms dep do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} via {dep}"
        found := found.insert ax
    return found
  let ax ← scan.toIO' { fileName := target, fileMap := default, maxHeartbeats := 0 } { env }
  IO.println s!"Module {target}"
  IO.println s!"Local constants {decls.size}, including {thms} theorem constants"
  IO.println s!"Distinct referenced constants from imports {external.size}"
  IO.println s!"Axioms {ax.toList.map toString}"
  let checked ← env.toKernelEnv.replay decls
  for (name, _) in decls.toList do
    unless (checked.find? name).isSome do
      throw (IO.userError s!"Absent after replay {name}")
  IO.println "All local mathematical declarations replayed and found in the kernel environment."

set_option maxHeartbeats 0 in
run_cmd do
  audit (← getEnv) ["Resolvent", "Spectral", "Branches", "Pencil",
    "HalfSpaces", "Multiplicity", "Localization", "Assembly", "Similarity", "Placement", "Schedule", "Jets", "Divisor", "Scalar", "Shift", "Realization", "Gauge", "Pairing", "Reduction", "Descent", "Endpoint", "Separation", "Splitting", "TailWeights", "Orbit", "BlockRatio", "MatchingSpace", "BlockAction", "ShiftCyclic", "MatchingEndpoint", "PowerTests", "ChartTests", "ConjugatedPowers", "NormalizedTests", "FlagRecovery", "RowCorrection", "ProvisionalRows", "GradedJets", "ReciprocalProduct", "LogUpdate", "Prolongation", "InterpolatedRows", "CoupledPowers", "CutEstimates", "CutLimit", "InterpolationStep", "FirstCoupling", "KrylovCoupling", "OrbitSchedule", "PrefixCancellation", "DiagonalBounds", "UniformTails", "DiskFactors", "PrefixBounds", "CutPowers", "CutTranspose", "PhysicalTails", "InverseFormula", "BoundedInverse", "ComparisonIdentity", "ComparisonTail", "RowTransport", "PhysicalStep", "BlockEndpoints", "BridgeEstimate", "FiniteBlocks", "OuterShift", "SignedDiagonal", "PowerEstimate", "StageEstimates", "SequenceBlocks", "SchurBounds", "PhysicalEstimates", "AdmissibleRows", "FrameCoordinates", "PhysicalBasis", "NextModel", "BoundaryShift", "CoordinatesIdentity", "PhysicalSchedule", "PhysicalRun", "RowTranspose", "MatrixEntries", "RestrictedEntries", "TriangularBlocks", "FlagProducts", "FirstRecovery", "LastRecovery", "PhysicalTests", "SeparationStep", "PolynomialBudget", "PowerBudget", "AdaptiveStage", "LaterErrors", "AdaptiveRun", "BoundedModel", "CompressedPowers", "RepeatedOperators", "SignedOperators", "SequenceGrowth", "ModelMoments", "RowGrowth", "MomentMatching", "CellOrder", "DyadicCells", "CopiedFunction", "DensityVectors", "CellIntegrals", "DensitySteps", "DensityLimit", "CutPairing", "CellAverages", "LiftedMoments", "IntegralTranspose", "DensitySeed", "NonzeroDensity", "IntegralRun", "CutRefinement", "StepLimits", "StepDensity", "DenseRange", "StepOperators", "LebesgueLimits", "LiftPowers", "SharpGaps", "SparseLifts", "LebesgueRows", "LebesgueStages", "SeparationEstimates", "StepPolynomials", "LeafPayoff", "RetainedSlots", "PolynomialDescent", "GainInduction", "VisibleBlocks", "ReferenceSteps", "UnitSteps", "PositiveStep", "LebesgueCyclic", "HalfLineScalar", "SpectrumAtZero", "HalfLineSpectrum", "SlotMatching", "SplitPair", "MatchedCosts", "JointDescent", "ReverseVisibility", "ReverseGain", "BothLimits", "StepDuality", "CommonDomain", "EndpointGraph", "CoreMoves", "CommonAlignment", "PairedConstruction", "PencilTransfer", "MatchedBox", "JointPayoff", "ClippedLoss", "VisibilityCriterion", "GridSamples", "Averaging", "GridPairing", "BoundedWitness", "SumWitness", "EndpointActions", "ExactSpaces", "LiftAlgebra", "SpatialCuts", "Pasting", "PairConvergence", "MeanProjection", "TilePermutation", "MatchingIntegral", "AveragingError", "SpaceSeparation", "SimultaneousOrbits", "ExcessTests", "DualVisibility", "DualWitness", "OrderContinuity", "NormSamples", "NormPayoffs", "NormSeparation", "NormOrbits", "SimultaneousPencil", "IndicatorMasks", "LebesgueModel", "LebesgueCuts", "IntegralPair", "OrderDensity", "SmallIntervals", "LebesgueOrder", "HalfLineTheorem", "IntegralCore", "HighValues", "AssociateSum", "AssociateCuts", "AssociateLimits", "AssociateTransfer", "ReverseResidual", "IntegralSampling", "IntegralSeparation", "IntegralOrbits", "CoreFunctionals", "IntegralAssociate", "CommonRoots", "ScaleAction", "CommonActions", "PhaseAction", "AssociateNorm", "DualEndpoint", "EndpointPencils", "ScaleTheorem", "HalfLinePencils", "WeightedHilbert", "HilbertBound", "WeightedDensity", "InfinityPairing", "InfinityDual", "LebesgueGraph", "SumFunctions", "DistributionLevels", "RearrangedModulus", "ExcessIntegral", "AreaBounds", "Clipping", "OptimalDecomposition", "FunctionalIdentity", "SymmetricSpaces", "SymmetricCoordinates", "FullSymmetry", "InfinityModel", "OneModel", "EndpointIdentities", "RearrangementTheorem"]
