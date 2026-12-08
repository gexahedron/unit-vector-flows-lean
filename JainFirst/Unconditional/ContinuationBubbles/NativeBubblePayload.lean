module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionPhysicalCore

/-! The data needed for future relative-class accounting is kept on the
actual positive sphere or disc. For discs it is the oriented relative
class of the very same map on the frozen original brane. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)

/-- No auxiliary positive-area class and no reparametrized target label
replaces these actual sphere or disc maps. Their marked values may be
matched to a parent only after the physical neck check. -/
inductive NativeFrozenBubblePayload (D : ContinuationData form) (p : R2)
    (lower upper : Set M) where
  | sphere (s : HolomorphicSphere (D.complexStructure.freezeSmooth p))
      (hn : ∃ x y, s.val x ≠ s.val y) (hp : 0 < s.area form)
  | disc (top : Bool) (hp : p.2 = if top then 1 else 0)
      (d : HolomorphicDisc I (if top then upper else lower) (D.complexStructure.freezeSmooth p))
      (hn : d.val.Nonconstant) (hpos : 0 < d.val.area form)

variable {D : ContinuationData form} {p : R2} {lower upper : Set M}

def NativeFrozenBubblePayload.attachmentValue :
    NativeFrozenBubblePayload D p lower upper → M
  | .sphere s _ _ => s.val OnePoint.infty
  | .disc _ _ d _ _ => d.val 1

def NativeFrozenBubblePayload.area :
    NativeFrozenBubblePayload D p lower upper → ℝ
  | .sphere s _ _ => s.area form
  | .disc _ _ d _ _ => d.val.area form

/-- A genuine disc supplies a class in the homology of its own labelled
topological pair; a sphere supplies the complete continuous sphere for
the absolute class map. No comparison/collar transport is inserted here. -/
def NativeFrozenBubblePayload.topologicalData :
    NativeFrozenBubblePayload D p lower upper →
      C(OnePoint ℂ,M) ⊕ (Σ top : Bool, DiscClass (if top then upper else lower))
  | .sphere s _ _ => Sum.inl ⟨s.val,s.property.1.continuous⟩
  | .disc top _ d _ _ => Sum.inr ⟨top,d.val.relClass⟩

theorem NativeFrozenBubblePayload.area_pos (x : NativeFrozenBubblePayload D p lower upper) :
    0 < x.area := by cases x <;> assumption

theorem NativeFrozenBubblePayload.disc_attachment_mem
    (top : Bool) (hp : p.2 = if top then 1 else 0)
    (d : HolomorphicDisc I (if top then upper else lower) (D.complexStructure.freezeSmooth p))
    (hn : d.val.Nonconstant) (hpos : 0 < d.val.area form) :
    (NativeFrozenBubblePayload.disc top hp d hn hpos).attachmentValue ∈
      (if top then upper else lower) := by
  exact d.val.boundary (by simp [discBoundary])

/-- The actual first-bubble extraction supplies the same marked map and
class payload that will be used in an attached tree. This deliberately does
not identify its infinity value with the parent before the neck argument. -/
theorem native_selected_physical_payload
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (D : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮(𝓘(ℝ,R2).prod I),(𝓘(ℝ,R2).prod I)⟯ (R2 × M))
    (e : R2 × M → W) (K lower upper : Set M)
    (w : ℕ → ℂ → R2 × M) (p : R2) (A : ℝ)
    (h : SelectedNativePhysicalBubbleOn D G e K (fun top ↦ if top then upper else lower) w p A) :
    ∃ b : NativeFrozenBubblePayload D p lower upper, b.area ≤ A ∧ b.attachmentValue ∈ K := by
  rcases h with ⟨_,_,_,_,_,hs | hd⟩
  · rcases hs with ⟨_,s,_,hn,ha,hA,_,_,hK,_,_⟩
    exact ⟨.sphere s hn ha,hA,hK OnePoint.infty⟩
  · rcases hd with ⟨top,hp,Γ,_,hd,_,_⟩
    have hp' : p.2 = if top then 1 else 0 := hp
    simp only [ContinuousLinearEquiv.apply_symm_apply] at hd
    rcases hd with ⟨d,hn,ha,hA,_,_,_,_,hK⟩
    exact ⟨.disc top hp' d hn ha,hA,hK (by simp)⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.topologicalData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.topologicalData

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.area_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.area_pos

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.disc_attachment_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeFrozenBubblePayload.disc_attachment_mem


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_selected_physical_payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_selected_physical_payload
