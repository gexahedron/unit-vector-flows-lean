module

public import JainFirst.Pairwise.NativeCylindricalBrokenNoConcentration
public import JainFirst.Pairwise.NativeCylindricalRigidConcentration
public import JainFirst.Unconditional.CrossBlock.Compactness.Concentration
public import JainFirst.NativeStripShiftDerivative
import all JainFirst.StripCompactnessRescaling

/-!
The actual embedded physical gradient on both true edges. Any unbounded
full-index-two sequence gives a genuinely concentrating subsequence of
literal longitudinal translates. The original chosen energy-index and
profile-mass theorems then rule out that concentration at the same weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Pairwise.GraphTrace StripCompactness
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option Elab.async false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance indexTwoBoundaryGradientExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)


local notation "inclusion" => cobordismFixedBoundary_fullAmbientInclusion D
set_option quotPrecheck false in
local notation "grad" v:max z:max => ‖fderivWithin ℝ (inclusion ∘ (v).complexMap) complexStrip z‖

include hRange₀ hRange₁ in
/-- Move a growing derivative into one fixed compact slice. Bounded-energy
concentration compactness would give bounded gradients there if its finite
bad set were empty, so an original-density concentration survives on a
strict subsequence of these actual translates. -/
theorem exists_concentrating_translate_of_unbounded_physical_gradient
    (hLag₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {K : Set (Xₘ D)} (hK : IsCompact K)
    {input output : HamiltonianChord A L₀ L₁} (u : ℕ → Strip A input output)
    {E : ℝ} (hE : ∀ n, (u n).energy ≤ E) (hWindow : ∀ n, range (u n).map ⊆ K)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ complexStrip)
    (hBlow : Tendsto (fun n ↦ grad (u n) (z n)) atTop atTop) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Concentrates D (fun n ↦ (u (σ n)).longitudinalShift (z (σ n)).re) := by
  classical
  let v (n : ℕ) := (u n).longitudinalShift (z n).re
  let line (t : ℝ) : ℂ := (t : ℂ) * Complex.I
  let w (n : ℕ) := line (z n).im
  let S : Set ℂ := line '' Icc (0 : ℝ) 1
  have hLine : Continuous line := Complex.continuous_ofReal.mul continuous_const
  have hS : IsCompact S := isCompact_Icc.image hLine
  have hSub : S ⊆ complexStrip := by
    rintro _ ⟨t, ht, rfl⟩
    change (line t).im ∈ Icc (0 : ℝ) 1
    simpa [line, Complex.mul_im] using ht
  have hw (n : ℕ) : w n ∈ S := ⟨(z n).im, hz n, rfl⟩
  have hwz (n : ℕ) : w n + ((z n).re : ℂ) = z n := by
    apply Complex.ext <;> simp [w, line, Complex.mul_im, Complex.mul_re]
  have hV (n : ℕ) : range (v n).map ⊆ K := by
    rintro _ ⟨q, rfl⟩
    simp only [v, Strip.longitudinalShift_map, compactStripShift_apply]
    exact hWindow n (mem_range_self _)
  have he := cobordismFixedBoundary_fullAmbientInclusion_isometry D
  have he' := (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion
  have heSmooth : ContMDiff (Iₘ D) 𝓘(ℝ, _) 1 inclusion := he'.contMDiff.of_le (by simp)
  have hGradEq (n : ℕ) : grad (v n) (w n) = grad (u n) (z n) := by
    dsimp only [v]
    rw [(u n).longitudinalShift_fderivWithin heSmooth (z n).re (hSub (hw n)), hwz n]
  obtain ⟨χ, hχ, hGet⟩ := exists_homogeneousStrip_concentration_subseq_confined
    (hω D) he he' hLag₀ hLag₁ hRange₀.symm hRange₁.symm hClosed₀ hClosed₁ hZero hK
  obtain ⟨σ, Z, limit, hσ, _, _, hMass, _, _, _, _, hGrad, _⟩ :=
    hGet v (fun n ↦ by simpa only [v, Strip.longitudinalShift_energy] using hE n) hV
  have hNonempty : Z.Nonempty := by
    by_contra hn
    have hz0 : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    have hSS : S ⊆ complexStrip \ (↑Z : Set ℂ) := by simpa only [hz0, Finset.coe_empty, sdiff_empty] using hSub
    obtain ⟨C, hC⟩ := hGrad S hS hSS
    obtain ⟨n, hn⟩ := ((hBlow.comp hσ.tendsto_atTop).eventually_gt_atTop C).exists
    have hBound : grad (v (σ n)) (w (σ n)) ≤ C := hC n (w (σ n)) (hw (σ n))
    rw [hGradEq] at hBound
    exact (not_lt_of_ge hBound) hn
  obtain ⟨x, hx⟩ := hNonempty
  exact ⟨σ, hσ, x, χ, hχ, hMass x hx⟩

/-- The selected original weight and energy-index/mass data exclude the
actual recentered blow-up. This bounds the physical gradient on the
entire closed domain, including the two true Lagrangian edges. -/
theorem selected_indexTwo_uniform_physical_gradient
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    (hLag₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    {K : Set (Xₘ D)} (hK : IsCompact K)
    {input output : HamiltonianChord A L₀ L₁} (hEnds : input ≠ output)
    (u : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (u n) = 2)
    (hWindow : ∀ n, range (u n).map ⊆ K) :
    ∃ C : ℝ, ∀ n z, z ∈ complexStrip → grad (u n) z ≤ C := by
  classical
  by_contra! h
  choose n z hz hLarge using fun k : ℕ ↦ h (k : ℝ)
  have hBlow : Tendsto (fun k ↦ grad (u (n k)) (z k)) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (hLarge k).le) tendsto_natCast_atTop_atTop
  obtain ⟨σ, _, hConc⟩ := exists_concentrating_translate_of_unbounded_physical_gradient D j₀ j₁ hRange₀ hRange₁
    hLag₀ hLag₁ hClosed₀ hClosed₁ hZero hK (u ∘ n)
    (fun k ↦ (NativeCylindricalRigid.energy_eq_first_of_constant_index
      D j₀ j₁ hRange₀ hRange₁ selection hEI u hTwo (n k)).le)
    (fun k ↦ hWindow (n k)) z hz hBlow
  exact not_concentrates D j₀ j₁ hRange₀ hRange₁ selection hEI hMass hReg hEnds _
    (fun k ↦ (levelIndex_longitudinalShift D j₀ j₁ hRange₀ hRange₁ selection hEI
      (u (n (σ k))) (z (σ k)).re).trans (hTwo (n (σ k)))) hConc

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_concentrating_translate_of_unbounded_physical_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_concentrating_translate_of_unbounded_physical_gradient

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_indexTwo_uniform_physical_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_indexTwo_uniform_physical_gradient

