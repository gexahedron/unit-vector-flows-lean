module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingChart
public import JainFirst.Unconditional.Extraction.SmallEnergy.ChartTransfer

/-! Finite packing of the literal original root charts. Distinct roots
are distant at the larger scale, so no attaching coordinates are
entered for this root-only seed. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationCentralEquationPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "HP" => boundaryHalfPlane

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

/-- Every root retains its actual ordered slot and its original finite
point; distinct roots may share a slot but never both coordinates. -/
abbrev OrderedPhysicalRootSite {N : ℕ} (Z : Fin (N + 1) → Finset R2) :=
  Σ i : Fin (N + 1), {p : R2 // p ∈ Z i}

/-- The root-only physical affine packing uses exactly the original
subsequence and one chart at every original selected point. Disjoint
root footprints and all compact test mass limits are literal, not
obtained by multiplying the curve energy by a comparison constant. -/
theorem physical_affine_packing_of_ordered_roots
    (u : ℕ → ContinuationStrip D lower upper input output)
    {N : ℕ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {F : ContinuationCentreFamily Pred N}
    (S : OrderedCentreRefinement F)
    (Z : Fin (N + 1) → Finset R2) (A : OrderedPhysicalRootSite Z → ℝ)
    (root : ∀ j : OrderedPhysicalRootSite Z,
      NativePhysicalRootChart u S.subsequence (S.centre j.1) j.2.1 (A j)) :
    ∃ (δ : ℝ), 0 < δ ∧
      ∃ (P : PhysicalAffinePacking u δ (Fintype.card (OrderedPhysicalRootSite Z)))
        (site : Fin (Fintype.card (OrderedPhysicalRootSite Z)) ≃ OrderedPhysicalRootSite Z),
        P.subsequence = S.subsequence ∧
        (∀ i, P.attachment i = ∅) ∧
        (∀ i, P.center i = fun n ↦ compactRootPhysicalCenter (root (site i)).edge
          (S.centre (site i).1 n) ((root (site i)).center n)) ∧
        (∀ i, P.scale i = fun n ↦ compactRootSignedScale (root (site i)).edge ((root (site i)).dilation n)) ∧
        (∀ i, P.map i = (root (site i)).map ∧ P.domain i = (root (site i)).domain ∧
          (∫ z in P.domain i, boundaryAreaDensity form (P.map i) (P.domain i) z) ≤ A (site i)) := by
  classical
  let J := OrderedPhysicalRootSite Z
  let site : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  let C (i : Fin (Fintype.card J)) (n : ℕ) :=
    compactRootPhysicalCenter (root (site i)).edge (S.centre (site i).1 n) ((root (site i)).center n)
  let r (i : Fin (Fintype.card J)) (n : ℕ) := compactRootSignedScale (root (site i)).edge ((root (site i)).dilation n)
  let domain (i : Fin (Fintype.card J)) := (root (site i)).domain
  let v (i : Fin (Fintype.card J)) := (root (site i)).map
  let energy (i : Fin (Fintype.card J)) := ∫ z in domain i, boundaryAreaDensity form (v i) (domain i) z
  obtain ⟨δ,hδ,hGap⟩ := exists_pos_le_of_finset Finset.univ energy
    (fun i _ ↦ (root (site i)).area_pos)
  have hD (i : Fin (Fintype.card J)) : IsClosed (domain i) := by
    change IsClosed (root (site i)).domain
    rcases (root (site i)).domain_native with hd | hd
    · exact hd.symm ▸ isClosed_univ
    · exact hd.symm ▸ (isClosed_le continuous_const continuous_im)
  have hDiff (i j : Fin (Fintype.card J)) (hne : i ≠ j) :
      (site i).1 ≠ (site j).1 ∨ (site i).2.1 ≠ (site j).2.1 := by
    by_contra! h
    apply hne
    apply site.injective
    rcases hs : site i with ⟨l,x⟩
    rcases ht : site j with ⟨m,y⟩
    rw [hs,ht] at h
    obtain ⟨rfl,hy⟩ := h
    exact congrArg (Sigma.mk l) (Subtype.ext hy)
  let P : PhysicalAffinePacking u δ (Fintype.card J) :=
    { subsequence := S.subsequence
      strict := S.strict_subsequence
      center := C
      scale := r
      domain := domain
      domain_native := fun i ↦ (root (site i)).domain_native
      attachment := fun _ ↦ ∅
      map := v
      area_integrable := fun i ↦ (root (site i)).area_integrable
      area_gap := fun i ↦ hGap i (Finset.mem_univ i)
      scale_nonzero := fun i ↦ Eventually.of_forall fun n ↦ by
        apply abs_pos.1
        change 0 < |compactRootSignedScale (root (site i)).edge ((root (site i)).dilation n)|
        rw [compactRootSignedScale_abs]
        exact abs_pos.2 ((root (site i)).dilation_pos n).ne'
      pair := fun i j hne ↦ BubbleChartPair.distant
        (compact_ordered_root_charts_distant S (hDiff i j hne)
          (root (site i)).edge (root (site j)).edge
          (root (site i)).edge_correct (root (site j)).edge_correct
          (root (site i)).center_limit (root (site j)).center_limit (root (site i)).dilation_pos
          (root (site i)).dilation_zero (root (site j)).dilation_zero)
      native_test := fun m i ↦ ((root (site i)).exact_test.trimmed (hD i) ∅ m).1
      native_test_area := fun m i ↦ ((root (site i)).exact_test.trimmed (hD i) ∅ m).2 }
  exact ⟨δ,hδ,P,site,rfl,fun _ ↦ rfl,fun _ ↦ rfl,fun _ ↦ rfl,
    fun i ↦ ⟨rfl,rfl,(root (site i)).area_cap⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.physical_affine_packing_of_ordered_roots' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.physical_affine_packing_of_ordered_roots

