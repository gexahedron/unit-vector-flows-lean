module

public import JainFirst.StripBubble4Blowup
public import JainFirst.J0TriangleDiscCompactness
import all JainFirst.TrineLagrangian

/-!
# Native boundary gradient control below the triangle energy gap

At a triangle edge, actual derivative blow-up costs at least `2π`. The sphere
branch costs at least `4π`. Consequently an energy budget strictly below `2π`
gives a uniform native embedded gradient bound near each finite edge point,
simultaneously for all strips with that budget and the fixed native data.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {D : StripData trineProductForm} {L₀ L₁ : Set TrineProduct}
  {input output : HamiltonianChord D L₀ L₁}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Actual native derivative blow-up at a triangle edge costs at least `2π`.
The disc and sphere area thresholds are discharged by the checked `J₀` results. -/
theorem two_pi_le_native_budget_of_boundary_derivative_blowup
    {e : TrineProduct → W} (he : IsEmbedding e)
    (he' : IsImmersion triangleModel 𝓘(ℝ, W) ∞ e)
    (upper : Bool) (hlabel : (if upper then L₁ else L₀) = triangle)
    (hJ : D.complexStructure.freezeSmooth (if upper then 1 else 0) =
      triangleProductStructure)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    {z : ℕ → ℂ} {z₀ : ℂ} (hz : ∀ n, z n ∈ StripCompactness.complexStrip)
    (hz₀ : z₀.im = if upper then 1 else 0) (hlim : Tendsto z atTop (𝓝 z₀))
    (hblow : Tendsto (fun n ↦ ‖fderivWithin ℝ (e ∘ (u n).complexMap)
      StripCompactness.complexStrip (z n)‖) atTop atTop)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) : 2 * Real.pi ≤ A := by
  let : ChartedSpace (Fin 3 → ℝ) TrineLevel := trineLevelChartedSpace
  let : IsManifold 𝓘(ℝ, Fin 3 → ℝ) ∞ TrineLevel := trineLevelIsManifold
  let : CompactSpace TrineLevel := trineLevelCompactSpace
  have hrange : range (Subtype.val : TrineLevel → TrineProduct) = triangle := by
    ext x
    simp [triangle]
  have h := StripCompactness.exists_bubble_of_native_boundary_derivative_blowup
    isSymplectic_trineProductForm he he' isLagrangianEmbedding_trineLevel upper
    (hlabel.trans hrange.symm) hJ u hH hz hz₀ hlim hblow hA
  rw [hrange] at h
  rcases h with ⟨s, hs, ha⟩ | ⟨d, hd, ha, -⟩
  · have hgap := triangleProduct_four_pi_le_sphere_area s hs
    linarith [Real.pi_pos]
  · exact (triangleProduct_two_pi_le_disc_area d hd).trans ha

/-- For fixed zero-Hamiltonian native data, every energy budget strictly below
`2π` gives a uniform embedded gradient bound near each selected triangle edge
point, for all actual strips in that budget. No convergence hypothesis is used. -/
theorem exists_native_boundary_gradient_bound_below_two_pi
    {e : TrineProduct → W} (he : IsEmbedding e)
    (he' : IsImmersion triangleModel 𝓘(ℝ, W) ∞ e)
    (upper : Bool) (hlabel : (if upper then L₁ else L₀) = triangle)
    (hJ : D.complexStructure.freezeSmooth (if upper then 1 else 0) =
      triangleProductStructure)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) {A : ℝ} (hA : A < 2 * Real.pi)
    {z₀ : ℂ} (hz₀ : z₀.im = if upper then 1 else 0) :
    ∃ r > 0, ∃ C : ℝ, ∀ u : Strip D input output, u.energy ≤ A →
      ∀ z ∈ StripCompactness.complexStrip ∩ ball z₀ r,
        ‖fderivWithin ℝ (e ∘ u.complexMap) StripCompactness.complexStrip z‖ ≤ C := by
  classical
  by_contra! hbad
  have hex (n : ℕ) : ∃ (u : Strip D input output) (z : ℂ), u.energy ≤ A ∧
      z ∈ StripCompactness.complexStrip ∧ dist z z₀ < 1 / ((n : ℝ) + 1) ∧
      (n : ℝ) < ‖fderivWithin ℝ (e ∘ u.complexMap) StripCompactness.complexStrip z‖ := by
    obtain ⟨u, hu, z, hz, hd⟩ :=
      hbad (1 / ((n : ℝ) + 1)) (by positivity) (n : ℝ)
    exact ⟨u, z, hu, hz.1, hz.2, hd⟩
  choose u z hu hz hdist hnorm using hex
  have hlim : Tendsto z atTop (𝓝 z₀) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hblow : Tendsto (fun n ↦ ‖fderivWithin ℝ (e ∘ (u n).complexMap)
      StripCompactness.complexStrip (z n)‖) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hnorm n).le) tendsto_natCast_atTop_atTop
  exact (not_le_of_gt hA) (two_pi_le_native_budget_of_boundary_derivative_blowup
    he he' upper hlabel hJ u hH hz hz₀ hlim hblow hu)

end JainFirst.Floer
