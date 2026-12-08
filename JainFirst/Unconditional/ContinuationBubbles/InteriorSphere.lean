module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorMass
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNativeMass
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryFrozenGraph
public import JainFirst.Unconditional.CrossBlock.Compactness.SphereRemoval
public import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity

/-! A nonconstant normalized physical continuation plane extends to an
actual sphere for the complex structure frozen at its attaching source. -/

@[expose] public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "TG" => TangentBundle IG (R2 × M)

/-- The finite-energy, constant-source-fibre graph limit gives an actual
positive-area sphere, and its chart at infinity gives its original
attaching value. The upper bound is exactly the native rescaled mass bound. -/
theorem exists_interior_sphere_of_physical_graph_limit
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {i : M → Y} (hi : IsEmbedding i) (hiS : ContMDiff I 𝓘(ℝ,Y) ∞ i)
    {K : Set M} (hK : IsCompact K)
    {w : ℂ → R2 × M} {p : R2} (hw : ContMDiff IC IG ∞ w)
    (hwK : ∀ z, (w z).2 ∈ K) (hBase : ∀ z, (w z).1 = p)
    (hNC : ∃ x y, w x ≠ w y)
    (hCR : ∀ z, mfderiv IC IG w z Complex.I =
      continuationPhysicalGraphACS hω.2 D (w z) (mfderiv IC IG w z (1 : ℂ)))
    {e : ℕ → ℂ → ℝ} (he : ∀ n, Integrable (e n)) (he₀ : ∀ n z, 0 ≤ e n z)
    {U : Set ℂ} (hU : MeasurableSet U)
    {c : ℕ → ℂ} {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (hInside : ∀ z, ∀ᶠ n in atTop, StableExtraction.planeRescale (c n) (ε n) z ∈ U)
    (hLim : ∀ z, Tendsto (fun n ↦ ε n ^ 2 * e n (StableExtraction.planeRescale (c n) (ε n) z))
      atTop (𝓝 (physicalGraphVerticalDensity D (⟨w z,mfderiv IC IG w z (1 : ℂ)⟩ : TG))))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, e n z) ≤ A) :
    ∃ s : HolomorphicSphere (D.complexStructure.freezeSmooth p),
      (∃ x y, s.val x ≠ s.val y) ∧ 0 < s.area form ∧ s.area form ≤ A ∧
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = (w z).2) ∧
      Tendsto (Prod.snd ∘ w) (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧
      ∀ x, s.val x ∈ K := by
  let v := Prod.snd ∘ w
  let J := D.complexStructure.freezeSmooth p
  have hJ : form.Tames J := continuation_frozen_tame D p
  have hEq : ∀ z, mfderiv IC I v z Complex.I = J (v z) (mfderiv IC I v z (1 : ℂ)) := by
    have h := frozen_physical_equation_of_graph (Diffeomorph.refl IG (R2 × M) ∞) hω.2 D
      (S := univ) uniqueMDiffOn_univ hw.contMDiffOn (fun z _ ↦ hBase z) (fun z _ ↦ by
        simpa only [mfderivWithin_univ,SmoothAlmostComplexStructure.pullback_refl] using hCR z)
    intro z
    have hAt := h.2 z (mem_univ z)
    simp only [mfderivWithin_univ] at hAt
    exact hAt
  have hv : ContMDiff IC I ∞ v := contMDiff_snd.comp hw
  have hb : Continuous (boundaryAreaDensity form v univ) := continuousOn_univ.1
    (StableExtraction.continuousOn_boundaryAreaDensity form uniqueDiffOn_univ
      (hv.of_le (by simp)).contMDiffOn)
  have hb₀ (z : ℂ) : 0 ≤ boundaryAreaDensity form v univ z := by
    rw [boundaryAreaDensity,mfderivWithin_univ,hEq]
    by_cases hz : mfderiv IC I v z (1 : ℂ) = 0
    · simp [hz]
    · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ hz).le
  have hLim' (z : ℂ) : Tendsto
      (fun n ↦ ε n ^ 2 * e n (StableExtraction.planeRescale (c n) (ε n) z)) atTop
      (𝓝 (boundaryAreaDensity form v univ z)) := by
    rw [← physicalGraphVerticalDensity_frozen_area D
      (hw.mdifferentiableAt (by simp)) (hBase z) (hEq z)]
    exact hLim z
  obtain ⟨hInt,hBound⟩ := rescaled_interior_mass_le he he₀ hU hε hInside
    hb.aestronglyMeasurable hb₀ hLim' hA
  obtain ⟨s,hs,harea,hinfty,hsK⟩ := CrossBlock.Confined.exists_holomorphicSphere_of_finite_area_plane_confined
    hi hiS hK hω hJ (hv.of_le (by norm_num)) hEq hInt hwK
  have hsNC : ∃ x y, s.val x ≠ s.val y := by
    obtain ⟨x,y,hxy⟩ := hNC
    refine ⟨(x : OnePoint ℂ),(y : OnePoint ℂ),?_⟩
    rw [hs,hs]
    exact fun h ↦ hxy (Prod.ext ((hBase x).trans (hBase y).symm) h)
  exact ⟨s,hsNC,CrossBlock.holomorphicSphere_area_pos s hJ hsNC,harea.trans_le hBound,hs,hinfty,hsK⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_sphere_of_physical_graph_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_sphere_of_physical_graph_limit
