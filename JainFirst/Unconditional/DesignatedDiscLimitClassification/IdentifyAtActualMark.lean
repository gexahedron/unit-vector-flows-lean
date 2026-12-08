module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.CanonicalRootedNode
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.StationaryMarks
public import JainFirst.Unconditional.DiscLimits.Identification
import all JainFirst.Unconditional.DiscLimits.Identification
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Unconditional.DiscFaceBuildings.Data
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Unconditional.DiscFaceBuildings.Normalize
import all JainFirst.Floer.V2.Bubbling

/-! Compare the exact already-classified rooted building with the
published designated minimal-disc face. It uses the original attaching
flags and no arbitrary choice of a different marked representative. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer Floer.UnaryStrip JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DiscLimits JainFirst.Unconditional.DiscFaceBuildings

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a,DiscClass (L a) → ℤ}

/-- Conditional on the literal outgoing-root convention, the actual
two-component shape is precisely the designated native face at its
own boundary mark. The root condition is not inferred from the old
rooted quotient. -/
theorem identifies_original_stationary_disc_face_at_actual_mark
    (hI : DiscFaceInputs D J μ)
    {B : ParametrizedBuilding D J} {a b k : O}
    {d : HolomorphicDisc I (L k) (J k)} {vDisc : Fin (B.val.edges+1)}
    (A : NativeOneDiscShape B a b k d vDisc)
    (hRoot : A.principal = 0) (hμ : μ k d.val.relClass = 2) :
    ∃ f : Floer.V2.StationaryBubbles D J μ 1 ![a,b]
      (unaryInputs D a b A.strip.input) A.strip.output,
      (Quotient.mk (buildingSetoid D J) B : FullBuilding D J) =
        discFaceBuilding μ hI 1 ![a,b] (unaryInputs D a b A.strip.input) A.strip.output f := by
  obtain ⟨hDiag,hMap⟩ := raw_unary_stationary_surface_map hI.markedStripData A.strip A.main_energy_zero
  obtain ⟨j,q,m,hLabel,hqEq,hq,hmEq,hEval⟩ :=
    actual_stationary_disc_attachment_evaluates_original_endpoint hI.markedStripData A
  have hData := A.rooted_nodeData hRoot
  rw [hqEq,hmEq] at hData
  fin_cases j
  · have hKB : k = b := hLabel
    subst k
    have hp : d.val m.val = A.strip.output.val chordFinish := hEval
    obtain ⟨fibre,w,hwMap,hwMark,hw⟩ := original_disc_at_literal_mark_in_native_fibre (μ b) d hμ m
      ⟨A.strip.output.val chordFinish,A.strip.output.property.2.1⟩ hp
    let f : Floer.V2.StationaryBubbles D J μ 1 ![a,b]
      (unaryInputs D a b A.strip.input) A.strip.output := ⟨Sum.inr fibre,hDiag⟩
    let C := nodeData D J
      (.main 1 ![a,b] (unaryInputs D a b A.strip.input) A.strip.output A.strip.domain A.strip.filled)
      (.disc b w.map) (q : OnePoint ℂ) ((markPoint w : ℂ) : OnePoint ℂ)
    have hC : B.val = C := by
      unfold C
      rw [hwMap]
      change _ = nodeData D J _ _ (q : OnePoint ℂ) (((w.mark 0).val : ℂ) : OnePoint ℂ)
      rw [hwMark]
      exact hData
    have hValid : C.Valid D J := hC ▸ B.property
    have eqB : B = ⟨C,hValid⟩ := Subtype.ext hC
    refine ⟨f,(congrArg (Quotient.mk (buildingSetoid D J)) eqB).trans ?_⟩
    exact mk_nodeData_eq_discFaceBuilding hI ![a,b] (unaryInputs D a b A.strip.input)
      A.strip.output f A.strip.domain A.strip.filled hMap hq w hw hValid
  · have hKA : k = a := hLabel
    subst k
    have hp : d.val m.val = A.strip.output.val chordStart := hEval
    obtain ⟨fibre,w,hwMap,hwMark,hw⟩ := original_disc_at_literal_mark_in_native_fibre (μ a) d hμ m
      ⟨A.strip.output.val chordStart,A.strip.output.property.1⟩ hp
    let f : Floer.V2.StationaryBubbles D J μ 1 ![a,b]
      (unaryInputs D a b A.strip.input) A.strip.output := ⟨Sum.inl fibre,hDiag⟩
    let C := nodeData D J
      (.main 1 ![a,b] (unaryInputs D a b A.strip.input) A.strip.output A.strip.domain A.strip.filled)
      (.disc a w.map) (q : OnePoint ℂ) ((markPoint w : ℂ) : OnePoint ℂ)
    have hC : B.val = C := by
      unfold C
      rw [hwMap]
      change _ = nodeData D J _ _ (q : OnePoint ℂ) (((w.mark 0).val : ℂ) : OnePoint ℂ)
      rw [hwMark]
      exact hData
    have hValid : C.Valid D J := hC ▸ B.property
    have eqB : B = ⟨C,hValid⟩ := Subtype.ext hC
    refine ⟨f,(congrArg (Quotient.mk (buildingSetoid D J)) eqB).trans ?_⟩
    exact mk_nodeData_eq_discFaceBuilding hI ![a,b] (unaryInputs D a b A.strip.input)
      A.strip.output f A.strip.domain A.strip.filled hMap hq w hw hValid

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.identifies_original_stationary_disc_face_at_actual_mark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.identifies_original_stationary_disc_face_at_actual_mark
