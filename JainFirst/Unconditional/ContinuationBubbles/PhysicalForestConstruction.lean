module

public import JainFirst.Unconditional.ContinuationBubbles.MatchedPhysicalForest
public import JainFirst.Unconditional.ContinuationBubbles.NearestPhysicalAncestor

/-! The forest of a complete matched affine packing uses its nearest
actual represented ancestor and the unique native affine attachment point.
The analytic neck checks enter as target-value equalities, not new labels. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles
open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

variable {u : ℕ → ContinuationStrip D lower upper input output} {δ : ℝ} {N : ℕ}
  (P : PhysicalAffinePacking u δ N)

def immediateNativeAncestor (i j : Fin N) : Prop :=
  NativeAffineParent P.center P.scale P.attachment i j ∧
    ∀ k, NativeAffineParent P.center P.scale P.attachment i k → k ≠ j →
      NativeAffineParent P.center P.scale P.attachment j k

/-- The actual attaching point is unique on the current common subsequence. -/
theorem native_attachment_coordinate_unique {i j : Fin N} {z z' : ℂ}
    (hz : Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z))
    (hz' : Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z')) :
    z = z' :=
  tendsto_nhds_unique hz hz'

/-- Classification of a component as an original-level root, or as having
one actual nearest represented ancestor with a uniquely forced coordinate. -/
theorem native_parent_site_or_root (i : Fin N) :
    (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) ∨
    ∃ j z, immediateNativeAncestor P i j ∧ z ∈ P.attachment j ∧
      Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z) := by
  by_cases h : ∃ j, NativeAffineParent P.center P.scale P.attachment i j
  · obtain ⟨j,hj,_⟩ := exists_unique_nearest_native_ancestor P.scale_nonzero P.pair h
    obtain ⟨z,hz,ht,_⟩ := hj.1
    exact Or.inr ⟨j,z,hj,hz,ht⟩
  · exact Or.inl h

/-- Package the actual marked physical objects once the original affine
neck equalities have been verified. The unique nearest ancestor is read
from the actual scales; geometry and classes remain those of P. -/
theorem exists_matched_native_forest_from_immediate_necks
    {ρ : Type*} (roots : ρ → NativeBubbleRootDatum form)
    (root : Fin N → ρ)
    (body : (i : Fin N) → NativeFrozenBubblePayload (roots (root i)).datum (roots (root i)).site
      (roots (root i)).lower (roots (root i)).upper)
    (hDomain : ∀ i, P.domain i = (body i).affineDomain)
    (hCurve : ∀ i, EqOn (P.map i) (body i).affineMap (P.domain i))
    (hRoot : ∀ i, (¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) →
      (body i).attachmentValue = (roots (root i)).filledValue)
    (hNeck : ∀ i j z, immediateNativeAncestor P i j → z ∈ P.attachment j →
      Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z) →
      z ∈ P.domain j ∧ root i = root j ∧ (body i).attachmentValue = P.map j z) :
    ∃ F : MatchedNativeBubbleForest P roots, F.root = root ∧ HEq F.bubble body := by
  classical
  have hpar (i : Fin N) : ∃ s : Option (Fin N × ℂ),
      (s = none → ¬ ∃ j, NativeAffineParent P.center P.scale P.attachment i j) ∧
      (∀ j z, s = some (j,z) → immediateNativeAncestor P i j ∧ z ∈ P.attachment j ∧
        Tendsto (fun n ↦ (P.center i n - P.center j n) / (P.scale j n : ℂ)) atTop (𝓝 z)) := by
    rcases native_parent_site_or_root P i with h | ⟨j,z,hj,hz,hlim⟩
    · exact ⟨none,fun _ ↦ h,(fun _ _ e ↦ by cases e)⟩
    · refine ⟨some (j,z),(fun e ↦ by cases e),?_⟩
      intro j' z' e
      have ee : (j,z) = (j',z') := Option.some.inj e
      have ej : j = j' := congrArg (Prod.fst : Fin N × ℂ → Fin N) ee
      have ez : z = z' := congrArg (Prod.snd : Fin N × ℂ → ℂ) ee
      rw [← ej, ← ez]
      exact ⟨hj,hz,hlim⟩
  choose parent hnone hsome using hpar
  let F : MatchedNativeBubbleForest P roots := {
    root := root
    bubble := body
    domain_exact := hDomain
    curve_exact := hCurve
    parent := parent
    parent_site := by
      intro i j z h
      obtain ⟨hj,hz,hlim⟩ := hsome i j z h
      obtain ⟨hd,hr,_⟩ := hNeck i j z hj hz hlim
      exact ⟨hz,hd,hr,hlim,hj.1.choose_spec.2.2⟩
    parent_match := by
      intro i j z h
      obtain ⟨hj,hz,hlim⟩ := hsome i j z h
      exact (hNeck i j z hj hz hlim).2.2
    root_match := fun i h ↦ hRoot i (hnone i h) }
  exact ⟨F,rfl,HEq.rfl⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_attachment_coordinate_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_attachment_coordinate_unique

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_parent_site_or_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_parent_site_or_root

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_matched_native_forest_from_immediate_necks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_matched_native_forest_from_immediate_necks
