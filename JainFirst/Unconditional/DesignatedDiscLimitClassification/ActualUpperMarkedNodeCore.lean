module

public import JainFirst.NativeInterface.V2.Boundary
public import JainFirst.Floer.V2.Bubbling
import all JainFirst.NativeInterface.V2.Boundary
import all JainFirst.Floer.V2.Bubbling

/-! Native face realization from the original node on the second
boundary label. The building validation itself identifies the actual
disc evaluation, even if the old carrier orders the disc first. -/

@[expose] public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open Floer JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-- The upper summand of the original stationary-face carrier.
Only its implementation unfolds the non-exposed exact native subtype. -/
@[no_expose] def actualUpperMarkedStationaryFace
    {X : Fin 2 → O}
    {input : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {output : D.Generators (X 0) (X (Fin.last 1))}
    (hDiag : input 0 = output)
    (f : MaslovTwoEvaluationFiber (J (X 1)) (μ (X 1))
      ⟨output.val chordFinish,output.property.2.1⟩) :
    Floer.V2.StationaryBubbles D J μ 1 X input output :=
  show Floer.V2.StationaryBubbleAt D J μ (X 0) (X 1) (input 0) output from
    ⟨Sum.inr f,hDiag⟩

/-- The held one-edge actual building realizes the upper marked face.
The actual component map and node flag may not be replaced even by
another representative of the same evaluation fibre. -/
theorem actual_upper_stationary_faceRealization_at_literal_original_node
    {X : Fin 2 → O}
    {input : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {output : D.Generators (X 0) (X (Fin.last 1))}
    (hDiag : input 0 = output)
    {B : ParametrizedBuilding D J} {limit : FullBuilding D J}
    (hLimit : Quotient.mk (buildingSetoid D J) B = limit)
    (hOne : B.val.edges = 1)
    {vMain vDisc : Fin (B.val.edges+1)}
    (hMainZero : (B.val.component vMain).energy D J = 0)
    (hMainEnds : (B.val.component vMain).ends D J = [output.val,output.val])
    {d : HolomorphicDisc I (L (X 1)) (J (X 1))}
    (hDisc : B.val.component vDisc = .disc (X 1) d)
    (hμ : μ (X 1) d.val.relClass = 2)
    (e : Fin B.val.edges) (p : OnePoint ℂ) (m : discBoundary)
    (hNode :
      (B.val.parent e = vMain ∧ e.succ = vDisc ∧ B.val.link e = .node p (m.val : OnePoint ℂ)) ∨
      (B.val.parent e = vDisc ∧ e.succ = vMain ∧ B.val.link e = .node (m.val : OnePoint ℂ) p))
    (hAt : (B.val.component vMain).map D J p = output.val chordFinish) :
    ∃ (f : MaslovTwoEvaluationFiber (J (X 1)) (μ (X 1))
        ⟨output.val chordFinish,output.property.2.1⟩)
      (w : MarkedDisc (J (X 1)) 1 f.1.val),
      w.map = d ∧ w.mark 0 = m ∧
      (Quotient.mk _ w : DiscModuli (J (X 1)) 1 f.1.val) = f.2.val ∧
      ((B.val.parent e = vMain ∧ e.succ = vDisc ∧
        B.val.link e = .node p (((w.mark 0).val : ℂ) : OnePoint ℂ)) ∨
      (B.val.parent e = vDisc ∧ e.succ = vMain ∧
        B.val.link e = .node (((w.mark 0).val : ℂ) : OnePoint ℂ) p)) ∧
      let g := actualUpperMarkedStationaryFace (D := D) (J := J) (μ := μ) hDiag f
      FaceRealization D J μ X input output (Sum.inr g) limit ∧
      Floer.V2.stationaryBubbleClass D J μ 1 X input output g =
        JainFirst.PolygonClass.disc (X := TopCat.of M) L (X 1) d.val.relClass := by
  have hMatch : (B.val.component vMain).map D J p =
      (B.val.component vDisc).map D J (m.val : OnePoint ℂ) := by
    rcases hNode with ⟨hp,hq,hl⟩ | ⟨hp,hq,hl⟩
    · have h := B.property.2.1 e
      rw [hl,hp,hq] at h
      exact h.2.2.1
    · have h := B.property.2.1 e
      rw [hl,hp,hq] at h
      exact h.2.2.1.symm
  have hDiscAt : (B.val.component vDisc).map D J (m.val : OnePoint ℂ) = d.val m.val :=
    (congrArg (fun c : BuildingComponent D J ↦ c.map D J (m.val : OnePoint ℂ)) hDisc).trans rfl
  have hEval : d.val m.val = output.val chordFinish :=
    hDiscAt.symm.trans (hMatch.symm.trans hAt)
  have hDistinct : vMain ≠ vDisc := by
    intro he
    rw [he,hDisc] at hMainEnds
    have hImpossible : (0 : ℕ) = 2 := congrArg List.length hMainEnds
    exact (by decide : (0 : ℕ) ≠ 2) hImpossible
  let w : MarkedDisc (J (X 1)) 1 d.val.relClass :=
    ⟨d,rfl,⟨fun _ ↦ m,fun i j _ ↦ Subsingleton.elim i j⟩⟩
  have hMarked :
      DiscModuli.eval 0 (Quotient.mk _ w : DiscModuli (J (X 1)) 1 d.val.relClass) =
        (⟨output.val chordFinish,output.property.2.1⟩ : L (X 1)) := by
    apply Subtype.ext
    exact hEval
  let f : MaslovTwoEvaluationFiber (J (X 1)) (μ (X 1))
      ⟨output.val chordFinish,output.property.2.1⟩ :=
    ⟨⟨d.val.relClass,hμ⟩,⟨Quotient.mk _ w,hMarked⟩⟩
  refine ⟨f,w,rfl,rfl,rfl,hNode,?_,?_⟩
  · unfold actualUpperMarkedStationaryFace FaceRealization
    refine ⟨B,hLimit,hOne,rfl,vMain,vDisc,hDistinct,?_⟩
    unfold RepresentsStationaryBubble
    exact ⟨hMainZero,hMainEnds,⟨w,rfl,hDisc⟩⟩
  · unfold actualUpperMarkedStationaryFace
    rfl

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.actual_upper_stationary_faceRealization_at_literal_original_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.actual_upper_stationary_faceRealization_at_literal_original_node
