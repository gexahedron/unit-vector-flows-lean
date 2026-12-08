module

public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveBoundaryWeightCore
public import JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.PositiveFaceWeightReadback
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.PaperStage
import all JainFirst.Floer.StripTopologyCore

/-! Pointwise broken-boundary weight for every actual full bubble-free boundary
of the original selected ordinary stage, including its protected empty stage. -/

@[expose] public noncomputable section

open Filter Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

open Floer NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRetained
open JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
open JainFirst.Pairwise.NativeOrdinaryCoherentIndex JainFirst.Pairwise.GraphCoefficients
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity JainFirst.Unconditional.NativeRetainedUnaryGeometry
open JainFirst.Unconditional.DesignatedBrokenPairLimits
open JainFirst.Unconditional.DesignatedDiscLimitClassification

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance stagePositiveBoundaryFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {K V E : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (f : E → Kˣ)
  {ε rate δ cap : ℝ} {axes : Dart E → Vec3} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
  (hw : StageWeight G φ P δ)

local notation "BaseChord" => mixedStageChord G (P.data ∅) ∅

/-- This full building is the actual positive face of the two original isolated
strip orbits. The circulation weight of the whole boundary and eventually that
of every original approaching strip both equal their two stage-monomial weights
multiplied. No chosen gluing family or separate convergence hypothesis is used. -/
theorem stage_actual_broken_boundary_native_weight
    (hRegular : RetainedRegular G φ P hw)
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : BaseChord) (w : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o w)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {s : Finset E} {input output : mixedStageChord G (P.data s) s}
    {u : ℕ → (Stage.geometry G φ P s).Configurations ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output}
    {T : FullBuilding (Stage.geometry G φ P s) (Stage.boundaryStructure (E := E))}
    (h : FullConverges (Stage.geometry G φ P s) Stage.boundaryStructure ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output u T)
    (hSource : ∀ n,
      retainedIndex G φ F aL P hw Q (Stage.toStrip G φ P s input output (u n)).val = 2)
    (hBoundary : 0 < T.out.val.edges ∧ ¬ HasNativeBubbles T) :
    NativePositiveBoundaryWeight (D := Stage.geometry G φ P s)
      (J := Stage.boundaryStructure (E := E)) (μ := Stage.boundaryMaslov G φ)
      (a := none) (b := some s) (input := input) (output := output)
      (Stage.markedStripData G φ P s none (some s)) UnaryStrip.canonicalDomain
      (Stage.label_closed G φ none) (Stage.label_closed G φ (some s))
      (Stage.componentStable G φ P s) T (stageRetainedClassCharacter G φ f)
      (fun q ↦ (stripWeight f (stageExponent G φ s q.polygonClass) : K))
      (fun n ↦ (stageStripWeight G φ f (Stage.toStrip G φ P s input output (u n)).val : K)) := by
  have hPositive :=
    (stage_full_bubbleFree_boundary_positive_face G φ P hw hRegular
      hPacket hCap hδcap Q hQ h hSource).1 hBoundary
  refine nativePositiveBoundaryWeight_of_fullConverges
    (D := Stage.geometry G φ P s) (J := Stage.boundaryStructure (E := E))
    (μ := Stage.boundaryMaslov G φ) (a := none) (b := some s) (input := input) (output := output)
    (Stage.markedStripData G φ P s none (some s)) UnaryStrip.canonicalDomain
    (Stage.label_closed G φ none) (Stage.label_closed G φ (some s))
    (Stage.componentStable G φ P s) h hPositive (stageRetainedClassCharacter G φ f)
    (fun q ↦ (stripWeight f (stageExponent G φ s q.polygonClass) : K))
    (fun n ↦ (stageStripWeight G φ f (Stage.toStrip G φ P s input output (u n)).val : K))
    (fun q ↦ stageRetainedClassCharacter_orbit G φ f P s q) ?_
  intro n
  let v := Stage.toStrip G φ P s input output (u n)
  let q := stripPoint (P.data s) input output v
  have hQClass := nativeUnaryStripOrbitClass_stripPoint
    (D := Stage.geometry G φ P s) (a := none) (b := some s) (input := input) (output := output) v
  have hUClass : (Stage.geometry G φ P s).configurationClass ![none,some s]
      (unaryInputs (Stage.geometry G φ P s) none (some s) input) output (u n) =
      nativeUnaryStripOrbitClass (D := Stage.geometry G φ P s) (a := none) (b := some s) q :=
    (Stage.readback G φ P s input output (u n)).2.2.1.trans
      ((Stage.class_transport G φ P s v.val).trans hQClass.symm)
  calc
    _ = nativeClassCoefficient (stageRetainedClassCharacter G φ f)
          (nativeUnaryStripOrbitClass (D := Stage.geometry G φ P s) (a := none) (b := some s) q) :=
      congrArg (nativeClassCoefficient (stageRetainedClassCharacter G φ f)) hUClass
    _ = (stripWeight f (stageExponent G φ s q.polygonClass) : K) :=
      stageRetainedClassCharacter_orbit G φ f P s q
    _ = _ := rfl

end JainFirst.Unconditional.NativeClassFibreBrokenAcceptance

/-- info: 'JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_actual_broken_boundary_native_weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeClassFibreBrokenAcceptance.stage_actual_broken_boundary_native_weight
