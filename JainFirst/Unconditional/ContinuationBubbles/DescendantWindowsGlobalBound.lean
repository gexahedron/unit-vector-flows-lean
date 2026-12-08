module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsNativeBound
public import JainFirst.Unconditional.ContinuationBubbles.SelectedWindowsCylindricalGradient
public import JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-! An escaping child still uses its original physical density. Exact
autonomous endpoint coefficients allow one compact Hamiltonian
comparison window while keeping the original strip map unchanged. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralEquationPassage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 650000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The original physical density is controlled on the entire strip
when its actual Hamiltonian functions are represented on a compact
source window. The compact readback point is never differentiated. -/
theorem exists_confined_original_density_le_gradient_of_compact_hamiltonian_source
    (hf : form.IsNondegenerate) {e : M → V}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ,V) ∞ e)
    {K : Set M} (hK : IsCompact K) {A : Set R2} (hA : IsCompact A)
    (hSrc : ∀ q ∈ openStrip, ∃ p ∈ A, (fun x ↦ D.hamiltonian (q,x)) =
      fun x ↦ D.hamiltonian (p,x)) :
    ∃ C > 0, ∃ A ≥ 0, ∀ (u : ContinuationStrip D lower upper input output) (q : R2),
      q ∈ openStrip → stripMap u.map q ∈ K →
      let g := ‖fderivWithin ℝ (e ∘ stripMap u.map) closedStrip q‖
      continuationDensity D u.map q ≤ C * (g * (g + A)) := by
  obtain ⟨C,hC,hform⟩ := CrossBlock.Confined.exists_abs_eval₂_le_ambient_tangent_product_confined
    form he he' hK
  let X (z : R2) (x : M) := form.hamiltonianVectorField (fun y ↦ D.hamiltonian (z,y)) x
  have hHam : ContMDiff ((IR).prod I) 𝓘(ℝ) ((0 : WithTop ℕ∞) + 1)
      (uncurry (fun z x ↦ D.hamiltonian (z,x))) := D.hamiltonian.contMDiff.of_le (by simp)
  have hX : Continuous (fun p : R2 × M ↦ (⟨p.2,X p.1 p.2⟩ : TangentBundle I M)) :=
    (hf.contMDiff_hamiltonianVectorField_uncurry (J := IR) (n := 0) (by simp) hHam).continuous
  have hE := (he'.contMDiff.contMDiff_mvfderiv_apply (m := 0) (by simp)).continuous.comp hX
  obtain ⟨A₀,hA₀⟩ := (hA.prod hK).exists_bound_of_continuousOn hE.continuousOn
  refine ⟨C,hC,max A₀ 0,le_max_right _ _,?_⟩
  intro u q hq hqK
  let J := fderivWithin ℝ (e ∘ stripMap u.map) closedStrip q
  let x := stripMap u.map q
  have ho : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hc : closedStrip ∈ 𝓝 q :=
    mem_of_superset (ho.mem_nhds hq) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hm := ((u.smooth.mono (fun _ h ↦ Ioo_subset_Icc_self h)).contMDiffAt
    (ho.mem_nhds hq)).mdifferentiableAt (by simp)
  have hchain (w : R2) : mvfderiv I e x (mfderiv IR I (stripMap u.map) q w) = J w := by
    change _ = fderivWithin ℝ (e ∘ stripMap u.map) closedStrip q w
    rw [fderivWithin_of_mem_nhds hc,← mvfderiv_eq_fderiv_apply,
      mvfderiv_comp_apply q (he'.contMDiff.mdifferentiable (by simp) _) hm]
  have hS : ‖J (1,0)‖ ≤ ‖J‖ := (J.le_opNorm _).trans (by simp)
  have hT : ‖J (0,1)‖ ≤ ‖J‖ := (J.le_opNorm _).trans (by simp)
  change form.eval₂ x (mfderiv IR I (stripMap u.map) q (1,0))
    (mfderiv IR I (stripMap u.map) q (0,1) - X q x) ≤ C * (‖J‖ * (‖J‖ + max A₀ 0))
  apply (le_abs_self _).trans
  refine (hform x hqK _ _).trans ?_
  rw [map_sub,hchain (1,0),hchain (0,1)]
  obtain ⟨p,hp,hEq⟩ := hSrc q hq
  have hXeq : X q x = X p x := by
    dsimp [X]
    rw [hEq]
  have hH : ‖mvfderiv I e x (X q x)‖ ≤ max A₀ 0 := by
    rw [hXeq]
    exact (hA₀ (p,x) ⟨hp,hqK⟩).trans (le_max_left _ _)
  have hd : ‖J (0,1) - mvfderiv I e x (X q x)‖ ≤ ‖J‖ + max A₀ 0 :=
    (norm_sub_le _ _).trans (add_le_add hT hH)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hS hd (norm_nonneg _) (norm_nonneg _)) hC.le

/-- Exact left and right autonomous collars, at arbitrary cutoffs,
supply a global estimate for the same original Hamiltonian. This includes
nonzero endpoint Hamiltonians and neck-dependent cutoffs. -/
theorem exists_confined_original_density_le_gradient_of_autonomous_tails
    (hf : form.IsNondegenerate) {e : M → V}
    (he : IsEmbedding e) (he' : IsImmersion I 𝓘(ℝ,V) ∞ e)
    {K : Set M} (hK : IsCompact K)
    {a b : ℝ} (hab : a ≤ b) {Pminus Pplus : StripData form}
    (hNeg : D.ExactOnStripData Pminus (Iic a)) (hPos : D.ExactOnStripData Pplus (Ici b)) :
    ∃ C > 0, ∃ B ≥ 0, ∀ (u : ContinuationStrip D lower upper input output) (q : R2),
      q ∈ openStrip → stripMap u.map q ∈ K →
      let g := ‖fderivWithin ℝ (e ∘ stripMap u.map) closedStrip q‖
      continuationDensity D u.map q ≤ C * (g * (g + B)) := by
  refine exists_confined_original_density_le_gradient_of_compact_hamiltonian_source
    hf he he' hK ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
    fun q hq ↦ ?_
  have hq₂ : q.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hq
  by_cases hL : q.1 ≤ a
  · refine ⟨(a,q.2),⟨⟨le_rfl,hab⟩,hq₂⟩,?_⟩
    funext x
    exact (hNeg.hamiltonian q.1 hL q.2 x).trans (hNeg.hamiltonian a le_rfl q.2 x).symm
  by_cases hR : b ≤ q.1
  · refine ⟨(b,q.2),⟨⟨hab,le_rfl⟩,hq₂⟩,?_⟩
    funext x
    exact (hPos.hamiltonian q.1 hR q.2 x).trans (hPos.hamiltonian b le_rfl q.2 x).symm
  exact ⟨q,⟨⟨(lt_of_not_ge hL).le,(lt_of_not_ge hR).le⟩,hq₂⟩,rfl⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_confined_original_density_le_gradient_of_compact_hamiltonian_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_confined_original_density_le_gradient_of_compact_hamiltonian_source

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_confined_original_density_le_gradient_of_autonomous_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_confined_original_density_le_gradient_of_autonomous_tails
