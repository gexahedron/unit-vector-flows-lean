module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.RestrictGraphTame
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphProductLabels

/-! Restrict the literal fixed graph Lagrangian to the open tame target.
The restricted range is exactly the intersection, not a new label. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M F B N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B]
  {I' : ModelWithCorners ℝ F B} [TopologicalSpace N] [ChartedSpace B N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M}

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The domain is the full preimage of the open region. -/
def openGraphLabelSource (U : Opens M) {j : N → M} (hj : Continuous j) : Opens N :=
  ⟨j ⁻¹' (U : Set M), U.isOpen.preimage hj⟩

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
def openGraphLabel (U : Opens M) {j : N → M} (hj : Continuous j) :
    openGraphLabelSource U hj → U :=
  fun x ↦ ⟨j x, x.property⟩

theorem openGraphLabel_isLagrangian (U : Opens M) (hf : form.IsNondegenerate)
    {j : N → M} (hj : hf.IsLagrangianEmbedding I' j) :
    (hf.mpullback_subtype_val U).IsLagrangianEmbedding I'
      (openGraphLabel U hj.isImmersion.contMDiff.continuous) := by
  apply (SmoothTwoForm.IsNondegenerate.isLagrangianEmbedding_subtype_val_comp_iff).mp
  exact hj.comp_subtype_val (openGraphLabelSource U hj.isImmersion.contMDiff.continuous)

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
theorem openGraphLabel_range (U : Opens M) {j : N → M} (hj : Continuous j) :
    range (openGraphLabel U hj) = Subtype.val ⁻¹' range j := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,hxy⟩
    have hx : j x ∈ U := hxy ▸ y.property
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
theorem openGraphLabel_closed (U : Opens M) {j : N → M} (hj : Continuous j)
    (hclosed : IsClosed (range j)) : IsClosed (range (openGraphLabel U hj)) := by
  rw [openGraphLabel_range]
  exact hclosed.preimage continuous_subtype_val

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.openGraphLabel_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.openGraphLabel_isLagrangian
