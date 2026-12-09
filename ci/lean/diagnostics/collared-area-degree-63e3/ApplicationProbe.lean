module

public import JainFirst.Unconditional.ContinuationCollaredAreaDegree.Core
public import JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection
import Lean

/-! Scratch diagnostic only; stricter heartbeat cutoff, no proof acceptance claim. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredAreaDegree.DiagnosticProbe

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open GraphTrace NativeCylindricalReindex NativeCylindricalGraph
open CylindricalGraphBraneAttachment NativeCylindricalBroken.Characters
open NativeCylindricalSelectedComparison
open JainFirst.Unconditional.CrossBlock
open JainFirst.Unconditional.ContinuationCollaredClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  (P : StripData (sphereProductForm (Dart E)))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (s : Finset E)
  (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "IA" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "LowerFibre" => compactSupport edge (chordFinalLower P G.vertexConstraint)
local notation "Upper" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "Labels" => stripLabels (cobordismFixedBoundaryLower W.outgoingProfile LowerFibre) Upper
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "hW" => contDiff_cylindricalTestProfile W.H (W.C + 1)
local notation "ev" => (movingEvaluation G φ edge (chordTimeOneHomeomorph P hω)
  (chordTimeOneHomotopic P hω) hR (Fact.out (p := R < 1 / 8)) s W.outgoingProfile :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] (E → ℤ))

local instance actualClassesTraceCharts : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance actualClassesTraceManifold :
    IsManifold (𝓘(ℝ, (ℝ × ℝ) × ℝ)) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local notation "area" => (pairArea RD
  (lowerEmbedding G φ edge P (profile := W.outgoingProfile) hW) (upperEmbedding edge hR s)
  (L₀ := cobordismFixedBoundaryLower W.outgoingProfile LowerFibre) (L₁ := Upper)
  (lowerEmbedding_range G φ edge P (profile := W.outgoingProfile) hW)
  (upperEmbedding_range edge hR s)
  (lowerEmbedding_isLagrangian G φ edge P (profile := W.outgoingProfile) hW)
  (upperEmbedding_isLagrangian edge hR s) :
  PolygonClass (TopCat.of Target) Labels →ₗ[ℤ] ℝ)


/- Stage 1: expose the unchanged original maps as ordinary typed functions. -/
private def probePhysicalArea (A : PolygonClass (TopCat.of Target) Labels) : ℝ :=
  area A

private def probeOriginalEvaluation (A : PolygonClass (TopCat.of Target) Labels) : E → ℤ :=
  ev A

private def probeAbstractArea (A : PolygonClass (TopCat.of Target) Labels) : ℝ :=
  probePhysicalArea G φ edge P hR s W A

private def probeAbstractEvaluation (A : PolygonClass (TopCat.of Target) Labels) : E → ℤ :=
  probeOriginalEvaluation G φ edge P hR s W A

run_cmd Lean.logInfo "PROBE_STAGE_1_END: typed original functions and abstract canonical classes"

/- Stage 2: fix the original class's own implicit ambient/form/data before application. -/

variable {K K' : ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD)}
  {lower upper lower' upper' : ChordInterval → Set Target}
  {input output : C(ChordInterval, Target)}
  {clock clock' : ChordInterval → ℝ}
  (hclock : Continuous clock) (hclock' : Continuous clock')
  (u : ContinuationStrip K lower upper input output)
  (v : ContinuationStrip K' lower' upper' input output)
  (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) LowerFibre)
  (hUpper : ∀ c, upper c = Upper)
  (hLower' : ∀ c, lower' c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)) LowerFibre)
  (hUpper' : ∀ c, upper' c = Upper)


private def probeExplicitOriginalClass : PolygonClass (TopCat.of Target) Labels :=
  actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
    W hclock u LowerFibre Upper hLower hUpper

private def probeExplicitOriginalDifference : PolygonClass (TopCat.of Target) Labels :=
  actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
    W hclock u LowerFibre Upper hLower hUpper -
  actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K')
    W hclock' v LowerFibre Upper hLower' hUpper'

run_cmd Lean.logInfo "PROBE_STAGE_2_END: explicit original class and literal difference"

/- Stage 3: ordinary typed function applications to the exact original difference. -/
private def probeExplicitAliasArea : ℝ :=
  probePhysicalArea G φ edge P hR s W
    (actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
        W hclock u LowerFibre Upper hLower hUpper -
      actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K')
        W hclock' v LowerFibre Upper hLower' hUpper')

private def probeExplicitAliasEvaluation : E → ℤ :=
  probeOriginalEvaluation G φ edge P hR s W
    (actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
        W hclock u LowerFibre Upper hLower hUpper -
      actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K')
        W hclock' v LowerFibre Upper hLower' hUpper')

run_cmd Lean.logInfo "PROBE_STAGE_3_END: typed original function applications to literal difference"

/- Stage 4: determine whether explicit original-class parameters alone suffice. -/
private def probeExplicitDirectArea : ℝ :=
  area
    (actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
        W hclock u LowerFibre Upper hLower hUpper -
      actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K')
        W hclock' v LowerFibre Upper hLower' hUpper')

run_cmd Lean.logInfo "PROBE_STAGE_4_END: direct original LinearMap application with explicit class parameters"


/- Differential candidate: fix original parameters before imposing an expected class type. -/
private def probeExplicitOriginalClassInferred :=
  actualCollaredClass (ι := RD) (form := NativeCylindricalEdgeFirst.edgeForm RD) (D := K)
    W hclock u LowerFibre Upper hLower hUpper

/- Focused inspection only. Stage markers and failed declarations are not acceptance. -/
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass
#print axioms probeExplicitOriginalClass
#print axioms probeExplicitOriginalClassInferred

run_cmd do
  let env ← Lean.getEnv
  let fullEnv := env.setExporting false
  let original := `JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass
  let names : Array Lean.Name := #[original,
    ``probeExplicitOriginalClass, ``probeExplicitOriginalClassInferred]
  let headName (e : Lean.Expr) : String :=
    match e.consumeMData.getAppFn.consumeMData with
    | .const n _ => n.toString
    | .bvar i => s!"bound#{i}"
    | .fvar _ => "free-variable"
    | .sort _ => "Sort"
    | .forallE n _ _ _ => s!"forall:{n}"
    | .lam n _ _ _ => s!"lambda:{n}"
    | .letE n _ _ _ _ => s!"let:{n}"
    | _ => "other-expression"
  let render (e : Lean.Expr) : Lean.Elab.Command.CommandElabM String := do
    try
      Lean.Elab.Command.liftTermElabM do
        Lean.withOptions (fun o ↦ (o.set `pp.maxDepth (10 : Nat)).set `pp.maxSteps (1200 : Nat)) do
          return (← Lean.Meta.ppExpr e).pretty
    catch _ =>
      return "<bounded pretty-print unavailable>"
  for name in names do
    match fullEnv.find? name with
    | none => Lean.logInfo m!"SORRY_INSPECTION absent={name}"
    | some info =>
      let kind : String := match info with
        | .defnInfo _ => "definition"
        | .thmInfo _ => "theorem"
        | .opaqueInfo _ => "opaque"
        | .axiomInfo _ => "axiom"
        | _ => "other"
      let value? : Option Lean.Expr := match info with
        | .defnInfo v => some v.value
        | .thmInfo v => some v.value
        | _ => none
      let origin : String := match fullEnv.getModuleIdxFor? name with
        | none => "current-probe"
        | some idx => fullEnv.header.moduleNames[idx.toNat]!.toString
      Lean.logInfo m!"SORRY_INSPECTION name={name} kind={kind} origin={origin} type_has_sorry={info.type.hasSorry} value_available={value?.isSome} value_has_sorry={value?.map Lean.Expr.hasSorry}"
      let expressions : Array (String × Lean.Expr) := #[("type", info.type)] ++
        (match value? with | none => #[] | some v => #[("value", v)])
      for (tag, start) in expressions do
        let mut e : Lean.Expr := start.consumeMData
        let mut binderIndex : Nat := 0
        for _ in [:128] do
          match e with
          | .forallE n d body bi | .lam n d body bi =>
            Lean.logInfo m!"SORRY_BINDER declaration={name} part={tag} index={binderIndex} name={n} info={reprStr bi} domain_head={headName d} domain_has_sorry={d.hasSorry}"
            if d.hasSorry then
              Lean.logInfo m!"SORRY_BINDER_TYPE declaration={name} part={tag} index={binderIndex}: {← render d}"
            e := body.consumeMData
            binderIndex := binderIndex + 1
          | _ => break
        Lean.logInfo m!"SORRY_RESIDUAL declaration={name} part={tag} head={headName e} has_sorry={e.hasSorry} argument_count={e.getAppArgs.size}"
        if e.hasSorry then
          Lean.logInfo m!"SORRY_RESIDUAL_VALUE declaration={name} part={tag}: {← render e}"
        let fnInfo? := match e.consumeMData.getAppFn.consumeMData with
          | .const n _ => fullEnv.find? n
          | _ => none
        let mut fnType? : Option Lean.Expr := fnInfo?.map (fun ci ↦ ci.type.consumeMData)
        let args := e.getAppArgs
        for i in [:args.size] do
          let arg : Lean.Expr := args[i]!.consumeMData
          let mut parameter : String := "<unknown>"
          let mut binderInfo : String := "<unknown>"
          let mut isInstance : Bool := false
          match fnType? with
          | some (.forallE n _ body bi) =>
            parameter := n.toString
            binderInfo := reprStr bi
            isInstance := bi == .instImplicit
            fnType? := some (body.instantiate1 arg).consumeMData
          | _ => pure ()
          Lean.logInfo m!"SORRY_ARGUMENT declaration={name} part={tag} index={i} parameter={parameter} info={binderInfo} head={headName arg} has_sorry={arg.hasSorry}"
          if arg.hasSorry || parameter == "ι" || parameter == "form" || parameter == "D" || isInstance then
            Lean.logInfo m!"SORRY_ARGUMENT_VALUE declaration={name} part={tag} index={i}: {← render arg}"

end JainFirst.Unconditional.ContinuationCollaredAreaDegree.DiagnosticProbe
