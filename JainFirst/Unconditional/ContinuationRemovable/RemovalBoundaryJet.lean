module

public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingGraphCore
public import TauCeti.Topology.VectorBundle.Section
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! The original Hamiltonian-perturbed continuation equation on physical
source edges, using the genuine derivative within the closed source. No
smooth or equation-preserving outward extension is required. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

/-- The corrected time derivative and actual longitudinal derivative
through the within first jet, at the same physical datum and map value. -/
def LocalContinuationEquationWithin (D : ContinuationData form) (v : R2 → M)
    (S : Set R2) (z : R2) : Prop :=
  mfderivWithin IR I v S z (0,1) -
      form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z) =
    D.complexStructure.tangentEndomorphism (z,v z) (mfderivWithin IR I v S z (1,0))

/-- At interior points the within equation is literally the ordinary
native continuation equation, without changing its coefficients. -/
theorem localContinuationEquationWithin_iff_of_mem_nhds
    (D : ContinuationData form) {v : R2 → M} {S : Set R2} {z : R2} (hS : S ∈ 𝓝 z) :
    LocalContinuationEquationWithin D v S z ↔ LocalContinuationEquation D v z := by
  rw [LocalContinuationEquationWithin,LocalContinuationEquation,mfderivWithin_of_mem_nhds hS]

/-- The same within equation in the residual form used by the native
continuation strip and its linearized collar charts. -/
theorem localContinuationEquationWithin_iff_residual_zero
    (D : ContinuationData form) (v : R2 → M) (S : Set R2) (z : R2) :
    LocalContinuationEquationWithin D v S z ↔
      mfderivWithin IR I v S z (1,0) +
        D.complexStructure.tangentEndomorphism (z,v z)
          (mfderivWithin IR I v S z (0,1) -
            form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z)) = 0 := by
  let a := mfderivWithin IR I v S z (1,0)
  let b := mfderivWithin IR I v S z (0,1) -
    form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z)
  let J := D.complexStructure.tangentEndomorphism (z,v z)
  have hJ (d : TangentSpace I (v z)) : J (J d) = -d :=
    D.complexStructure.tangentEndomorphism_apply_apply _ d
  change b = J a ↔ a + J b = 0
  constructor
  · intro he
    rw [he,hJ,add_neg_cancel]
  · intro he
    have ha := eq_neg_of_add_eq_zero_left he
    rw [ha,map_neg,hJ,neg_neg]

private theorem closedStrip_eq_prod_for_jet :
    closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
  ext z
  simp [closedStrip]

private theorem openStrip_eq_prod_for_jet :
    openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
  ext z
  simp [openStrip]

private theorem closedStrip_uniqueDiff_for_jet : UniqueDiffOn ℝ closedStrip := by
  rw [closedStrip_eq_prod_for_jet]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

private theorem closedStrip_closure_for_jet : closure openStrip = closedStrip := by
  rw [openStrip_eq_prod_for_jet,closure_prod_eq,closure_univ,closure_Ioo zero_ne_one,
    closedStrip_eq_prod_for_jet]

/-- At every closed-strip point the bundled directional differential of
the actual map is continuous in the within first jet. The strip's unique
within differentiability also applies in any open local source window. -/
theorem continuousOn_closed_strip_within_first_jet
    {U : Set R2} (hU : IsOpen U) {v : R2 → M}
    (hv : ContMDiffOn IR I ∞ v (closedStrip ∩ U)) (a : R2) :
    ContinuousOn (fun z ↦ (⟨v z,mfderivWithin IR I v (closedStrip ∩ U) z a⟩ :
      TangentBundle I M)) (closedStrip ∩ U) := by
  let lift (z : R2) := (tangentBundleModelSpaceHomeomorph IR).symm (z,a)
  have hl : Continuous lift := (tangentBundleModelSpaceHomeomorph IR).symm.continuous.comp
    (continuous_id.prodMk continuous_const)
  exact ((hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_tangentMapWithin le_rfl
    (closedStrip_uniqueDiff_for_jet.inter hU).uniqueMDiffOn).comp hl.continuousOn (fun _ hz ↦ hz)

variable [FiniteDimensional ℝ E] [T2Space M]

/-- A genuinely smooth filled map satisfying the original equation on
the open physical strip satisfies it up to both physical boundaries.
The assertion is local on any open window; both source derivatives
are taken within precisely that window of the original closed strip. -/
theorem local_continuation_closed_jet_of_interior
    (hω : form.IsNondegenerate) (D : ContinuationData form)
    {U : Set R2} (hU : IsOpen U) {v : R2 → M}
    (hv : ContMDiffOn IR I ∞ v (closedStrip ∩ U))
    (hEq : ∀ z ∈ openStrip ∩ U, LocalContinuationEquation D v z) :
    ∀ z ∈ closedStrip ∩ U, LocalContinuationEquationWithin D v (closedStrip ∩ U) z := by
  let S := closedStrip ∩ U
  let O := openStrip ∩ U
  let d := mfderivWithin IR I v S
  let X (z : R2) := form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z,x)) (v z)
  let J (z : R2) := D.complexStructure.tangentEndomorphism (z,v z)
  let f (z : R2) := (⟨v z,d z (0,1)⟩ : TangentBundle I M)
  let g (z : R2) := (⟨v z,X z + J z (d z (1,0))⟩ : TangentBundle I M)
  have hO : IsOpen O := (isOpen_Ioo.preimage continuous_snd).inter hU
  have hOS : O ⊆ S := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hf : ContinuousOn f S := continuousOn_closed_strip_within_first_jet hU hv (0,1)
  have hp : ContMDiffOn IR ((IR).prod I) 0 (fun z ↦ (z,v z)) S :=
    contMDiff_id.contMDiffOn.prodMk (hv.of_le (by simp))
  have hHs : ContMDiff ((IR).prod I) 𝓘(ℝ) 1 (Function.uncurry
      (fun z x ↦ D.hamiltonian (z,x))) := D.hamiltonian.contMDiff.of_le (by simp)
  have hX : ContinuousOn (fun z ↦ (⟨v z,X z⟩ : TangentBundle I M)) S :=
    ((hω.contMDiff_hamiltonianVectorField_uncurry (n := 0)
      (by simp) hHs).comp_contMDiffOn hp).continuousOn
  have hJp := (D.complexStructure.contMDiff_tangentEndomorphism.of_le
    (show (0 : ℕ∞ω) ≤ ∞ by simp)).comp_contMDiffOn hp
  have hJ : ContinuousOn (fun z ↦ (⟨v z,J z (d z (1,0))⟩ : TangentBundle I M)) S :=
    (hJp.clm_bundle_apply (contMDiffOn_zero_iff.2
      (continuousOn_closed_strip_within_first_jet hU hv (1,0)))).continuousOn
  have hg : ContinuousOn g S := fun z hz ↦ (hX z hz).add_totalSpace ℝ (hJ z hz)
  have he : EqOn f g O := by
    intro z hz
    have hd : d z = mfderiv IR I v z :=
      mfderivWithin_of_mem_nhds (mem_of_superset (hO.mem_nhds hz) hOS)
    have h := hEq z hz
    change mfderiv IR I v z (0,1) - X z = J z (mfderiv IR I v z (1,0)) at h
    have ht : mfderiv IR I v z (0,1) = X z + J z (mfderiv IR I v z (1,0)) :=
      (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
    change (⟨v z,d z (0,1)⟩ : TangentBundle I M) = ⟨v z,X z + J z (d z (1,0))⟩
    rw [hd,ht]
  have hClosure : S ⊆ closure O := by
    change closedStrip ∩ U ⊆ closure (openStrip ∩ U)
    rw [← closedStrip_closure_for_jet]
    exact hU.closure_inter
  have heAll := he.of_subset_closure hf hg hOS hClosure
  intro z hz
  have hm := congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) (heAll hz)
  change (d z (0,1) : E) = X z + J z (d z (1,0)) at hm
  change d z (0,1) - X z = J z (d z (1,0))
  exact sub_eq_iff_eq_add.mpr (hm.trans (add_comm _ _))

/-- The same original equation on the full real closed strip, including
the derivatives needed at both physical trace lines. -/
theorem filled_closed_continuation_equation
    (hω : form.IsNondegenerate) (D : ContinuationData form) {v : R2 → M}
    (hv : ContMDiffOn IR I ∞ v closedStrip)
    (hEq : ∀ z ∈ openStrip, LocalContinuationEquation D v z) :
    ∀ z ∈ closedStrip, LocalContinuationEquationWithin D v closedStrip z := by
  have hv' : ContMDiffOn IR I ∞ v (closedStrip ∩ (univ : Set R2)) := by
    simpa only [inter_univ] using hv
  simpa only [inter_univ] using local_continuation_closed_jet_of_interior hω D isOpen_univ
    hv' (fun z hz ↦ hEq z hz.1)

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.continuousOn_closed_strip_within_first_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.continuousOn_closed_strip_within_first_jet
/-- info: 'JainFirst.Unconditional.ContinuationRemovable.local_continuation_closed_jet_of_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.local_continuation_closed_jet_of_interior
/-- info: 'JainFirst.Unconditional.ContinuationRemovable.filled_closed_continuation_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.filled_closed_continuation_equation

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.localContinuationEquationWithin_iff_of_mem_nhds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.localContinuationEquationWithin_iff_of_mem_nhds
/-- info: 'JainFirst.Unconditional.ContinuationRemovable.localContinuationEquationWithin_iff_residual_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.localContinuationEquationWithin_iff_residual_zero
