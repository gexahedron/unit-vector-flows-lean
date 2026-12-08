module

public import JainFirst.Unconditional.CrossBlock.Compactness.PunctureLimit
import all JainFirst.Unconditional.CrossBlock.Compactness.PunctureLimit
import Mathlib.Analysis.Hofer
import all JainFirst.LagrangianBoundaryEnergy

/-! Fixed-modulus shell control from compact confinement, actual energy
and a local Hofer first-exit argument. No common chart is an input. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "IC" => 𝓘(ℝ, ℂ)

/-- On any ball confined to the retained compact carrier, small genuine
symplectic area uniformly forces the radius-scaled derivative to be
arbitrarily small. This form is enough for a fixed-modulus shell and does
not make a common Darboux-chart assumption. -/
theorem exists_interior_small_scaled_gradient
    (hJ : form.Tames J) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {u : ℂ → M} {Ω : Set ℂ}, IsOpen Ω → ContMDiffOn IC I 3 u Ω →
      (∀ w ∈ Ω, mfderiv IC I u w Complex.I = J (u w) (mfderiv IC I u w (1 : ℂ))) →
      MapsTo u Ω K → ∀ {z : ℂ} {r : ℝ}, 0 < r → closedBall z r ⊆ Ω →
      IntegrableOn (boundaryAreaDensity form u univ) (ball z r) →
      (∫ w in ball z r, boundaryAreaDensity form u univ w) < δ →
      r * ‖fderiv ℝ (e ∘ u) z‖ < η := by
  obtain ⟨ζ,hζ,d,hd,B,hB,hmv⟩ :=
    CrossBlock.Confined.puncture_uniform_interior_estimate_confined hJ he heS hK
  let C := min (ζ / 4) (η / 4)
  have hC : 0 < C := lt_min (by positivity) (by positivity)
  have hCζ : 2 * C < ζ := by linarith [min_le_left (ζ / 4) (η / 4)]
  refine ⟨min d (C ^ 2 / (4 * B)),lt_min hd (by positivity),?_⟩
  intro u Ω hΩ hu hCR huK z r hr hR hInt hMass
  by_contra! hBig
  let f := e ∘ u
  have hf : ContDiffOn ℝ 3 f Ω :=
    contMDiffOn_iff_contDiffOn.mp ((heS.of_le (by simp)).comp_contMDiffOn hu)
  have hdf : ContinuousOn (fderiv ℝ f) Ω := hf.continuousOn_fderiv_of_isOpen hΩ (by norm_num)
  have hdiff (w : ℂ) (hw : w ∈ Ω) : DifferentiableAt ℝ f w :=
    (hf.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by norm_num)
  let X := closedBall z r
  let _ : CompleteSpace X := isClosed_closedBall.completeSpace_coe
  let φ : X → ℝ := X.domRestrict fun x ↦ ‖fderiv ℝ f x‖
  have hφ : Continuous φ := (hdf.norm.mono hR).domRestrict
  obtain ⟨s, hs, y, hsr, hyz, hprod, hbound⟩ :=
    hofer (X := X) ⟨z,mem_closedBall_self hr.le⟩ (r / 4) (by positivity) hφ
      (fun _ ↦ norm_nonneg _)
  let w : ℂ := y
  let D := ‖fderiv ℝ f w‖
  have hCP : C ≤ s * D := by
    have h := hprod
    change (r / 4) * ‖fderiv ℝ f z‖ ≤ s * D at h
    change η ≤ r * ‖fderiv ℝ f z‖ at hBig
    linarith only [h,hBig,min_le_right (ζ / 4) (η / 4)]
  have hD : 0 < D := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hs.le h]
  let l := C / D
  have hl : 0 < l := div_pos hC hD
  have hls : l ≤ s := (div_le_iff₀ hD).2 hCP
  have hlD : l * D = C := div_mul_cancel₀ _ hD.ne'
  have hwz : dist w z ≤ r / 2 := by
    change dist y ⟨z,mem_closedBall_self hr.le⟩ ≤ r / 2
    linarith
  have hBall (x : ℂ) (hx : x ∈ closedBall w l) : x ∈ ball z r := by
    have hxw := mem_closedBall.1 hx
    rw [mem_ball]
    linarith [dist_triangle x w z,hls.trans hsr]
  have hBallX : closedBall w l ⊆ X := fun x hx ↦ ball_subset_closedBall (hBall x hx)
  have hBd (x : ℂ) (hx : x ∈ closedBall w l) : ‖fderiv ℝ f x‖ ≤ 2 * D := by
    have h := hbound ⟨x,hBallX hx⟩ (by
      rw [Subtype.dist_eq,dist_comm]
      exact (mem_closedBall.1 hx).trans hls)
    exact h
  have hClose (x : ℂ) (hx : x ∈ closedBall w l) : ‖f x - f w‖ ≤ 2*C := by
    calc
      _ ≤ 2*D * ‖x-w‖ := (convex_closedBall w l).norm_image_sub_le_of_norm_fderiv_le
        (fun y hy ↦ hdiff y (hR (hBallX hy))) hBd (mem_closedBall_self hl.le) hx
      _ ≤ 2*D*l := by
        gcongr
        simpa only [dist_eq_norm] using mem_closedBall.1 hx
      _ = 2*C := by rw [mul_assoc,mul_comm D l,hlD]
  have hBΩ : ball w l ⊆ Ω := (ball_subset_closedBall.trans hBallX).trans hR
  have hwK : u w ∈ K := huK (hBΩ (mem_ball_self hl))
  have hClose' : MapsTo u (ball w l) (e ⁻¹' ball (e (u w)) ζ) := by
    intro x hx
    change dist (f x) (f w) < ζ
    rw [dist_eq_norm]
    exact (hClose x (ball_subset_closedBall hx)).trans_lt hCζ
  let A := boundaryAreaDensity form u univ
  have hSub : ball w (l / 2) ⊆ ball z r :=
    (ball_subset_ball (by linarith : l / 2 ≤ l)).trans (ball_subset_closedBall.trans hBall)
  have hInt' : IntegrableOn A (ball w (l / 2)) := hInt.mono_set hSub
  have hA0 (x : ℂ) (hx : x ∈ ball z r) : 0 ≤ A x := by
    change 0 ≤ boundaryAreaDensity form u univ x
    rw [boundaryAreaDensity,mfderivWithin_univ,
      hCR x (hR (ball_subset_closedBall hx))]
    by_cases hh : mfderiv IC I u x (1 : ℂ) = 0
    · simp [hh]
    · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ hh).le
  have hMassR : (∫ x in ball w (l/2), A x) ≤ ∫ x in ball z r, A x :=
    setIntegral_mono_set hInt (ae_restrict_of_forall_mem measurableSet_ball hA0) hSub.eventuallySubset
  have hLocal := hmv (half_pos hl) (by linarith) (hu.mono hBΩ)
    (fun x hx ↦ hCR x (hBΩ hx)) hwK hClose' hInt'
    (hMassR.trans_lt (hMass.trans_le (min_le_left _ _)))
  have hLow : C ^ 2 / 4 = (l / 2) ^ 2 * D ^ 2 := by rw [← hlD]; ring
  have hUp : B * (∫ x in ball z r, A x) < C ^ 2 / 4 := by
    have h := hMass.trans_le (min_le_right d (C ^ 2 / (4 * B)))
    have hh := (lt_div_iff₀ (by positivity : 0 < 4*B)).1 h
    linarith
  exact (not_lt_of_ge (show C ^ 2 / 4 ≤ B * (∫ x in ball z r, A x) by
    rw [hLow]
    exact hLocal.trans (mul_le_mul_of_nonneg_left hMassR hB.le))) hUp

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_interior_small_scaled_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_interior_small_scaled_gradient
