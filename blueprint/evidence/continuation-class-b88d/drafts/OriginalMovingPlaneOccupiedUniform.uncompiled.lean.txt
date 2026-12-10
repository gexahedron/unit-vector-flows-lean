module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalNativeInteriorDiscWholeMark
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedPlaneOrdered
import all JainFirst.StripBubble2Separation
import all JainFirst.StripCompactnessRescaling

/-! Locally uniform occupied plane readback for the original moving maps.
Actual native open windows and vanishing mass on complete compact clean
tests supply the interior-disc estimate. The same chosen mark and original
clock are retained. No boundary trace or small target image is assumed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StableExtraction ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "OpenC" => (Complex.im ⁻¹' Ioo (0:ℝ) 1)

private theorem positive_plane_affine_dist {c : ℂ} {d : ℝ} (hd : 0 < d) (x y : ℂ) :
    dist (planeRescale c d x) (planeRescale c d y) = d*dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  change ‖c+d • x-(c+d • y)‖ = d*‖x-y‖
  rw [add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hd]

private theorem positive_plane_affine_closedBall {c : ℂ} {d : ℝ}
    (hd : 0 < d) (z₀ : ℂ) (r : ℝ) :
    planeRescale c d '' closedBall z₀ r =
      closedBall (planeRescale c d z₀) (d*r) := by
  have hSurj (z : ℂ) : planeRescale c d (d⁻¹ • (z-c)) = z := by
    change c+d • (d⁻¹ • (z-c)) = z
    rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]
    abel
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact mem_closedBall.2 (by
      rw [positive_plane_affine_dist hd]
      exact mul_le_mul_of_nonneg_left (mem_closedBall.1 hx) hd.le)
  · intro hz
    let x := d⁻¹ • (z-c)
    have he : planeRescale c d x = z := hSurj z
    refine ⟨x,mem_closedBall.2 ?_,he⟩
    have hle : d*dist x z₀ ≤ d*r := by
      rw [← positive_plane_affine_dist hd,he]
      exact mem_closedBall.1 hz
    exact le_of_not_gt fun hh ↦ (not_lt_of_ge hle) (mul_lt_mul_of_pos_left hh hd)

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ} {shift : ℕ → ℝ}

local notation "IG" => ModelWithCorners.prod IR I
local notation "Gauge" => ((R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))

/-- The actual native plane window upgrades the same pointwise occupied
mark on every complete clean lens. The mass is the genuine original
shifted density with its literal affine Jacobian. -/
theorem native_selected_occupied_plane_lens_locally_uniform
    (hω : form.IsSymplectic) (D' : ContinuationData form)
    {q : R2} {K : Set M} (hK : IsCompact K)
    {e : R2 × M → W} (he : Isometry e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {c : ℕ → ℂ} {ρ : ℕ → ℝ}
    (V : NativePackedPlaneOpenWindows D' u σ shift q K c ρ)
    (hρ : ∀ n, 0 < ρ n)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (hBelow : RadialBelow d ρ)
    (Z : Finset ℂ) {x : M} (hx : x ∈ K)
    (hMass : ∀ T : Set ℂ, IsCompact T → T ⊆ (Z : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in T, (d n)^2*selectedShiftedBubbleDensity u σ shift n
        (planeRescale (c n) (d n) z)) atTop (𝓝 0))
    (hVal : ∀ z ∈ (Z : Set ℂ)ᶜ,
      Tendsto (fun n ↦ selectedBubbleWindowMap u σ shift n
        (L (planeRescale (c n) (d n) z))) atTop (𝓝 x)) :
    TendstoLocallyUniformlyOn
      (fun n z ↦ selectedBubbleWindowMap u σ shift n
        (L (planeRescale (c n) (d n) z))) (fun _ ↦ x) atTop (Z : Set ℂ)ᶜ := by
  classical
  let w := selectedBubbleWindowMap u σ shift
  let f := selectedShiftedBubbleDensity u σ shift
  apply Metric.tendstoLocallyUniformlyOn_iff.2
  intro ε hε z₀ hz₀
  obtain ⟨r₀,hr₀,hClean⟩ := Metric.mem_nhds_iff.1
    (Z.finite_toSet.isClosed.isOpen_compl.mem_nhds hz₀)
  let r := r₀/2
  have hr : 0 < r := half_pos hr₀
  let T := closedBall z₀ r
  have hTc : IsCompact T := isCompact_closedBall _ _
  have hTZ : T ⊆ (Z : Set ℂ)ᶜ :=
    (closedBall_subset_ball (by dsimp [r]; linarith)).trans hClean
  let Tn (n : ℕ) := planeRescale (c n) (d n) '' T
  have hTn (n : ℕ) : Tn n = closedBall (planeRescale (c n) (d n) z₀) (d n*r) :=
    positive_plane_affine_closedBall (hd n) z₀ r
  have hTnc (n : ℕ) : IsCompact (Tn n) := isCompact_affineFootprint hTc (c n) (d n)
  let b := ‖z₀‖+r+1
  have hb : 0 < b := by dsimp [b]; positivity
  have hMargin : ∀ᶠ n in atTop, d n*b < ρ n := by
    filter_upwards [hBelow.eventually (Iio_mem_nhds (one_div_pos.2 hb))] with n hn
    have hRatio : d n/ρ n < 1/b := hn
    simpa only [one_mul] using (div_lt_div_iff₀ (hρ n) hb).1 hRatio
  have hInside : ∀ᶠ n in atTop, MapsTo L (Tn n) (V.win n) := by
    filter_upwards [V.outer,hMargin] with n hOut hMarginN y hy
    obtain ⟨z,hz,rfl⟩ := hy
    apply hOut
    have hzBound : ‖z‖ ≤ b := by
      have h := dist_triangle z z₀ 0
      have hz' : dist z z₀ ≤ r := mem_closedBall.1 hz
      simp only [dist_zero_right] at h
      dsimp [b]
      linarith
    have hSmall := (mul_le_mul_of_nonneg_left hzBound (hd n).le).trans_lt hMarginN
    simpa only [mem_ball,planeRescale,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_pos (hd n)] using hSmall
  have hVol (n : ℕ) : volume.real (Tn n) = (d n)^2*volume.real T := by
    have h := integral_affineFootprint hTc.measurableSet (c n) (hd n).ne' (fun _ ↦ (1:ℝ))
    simpa only [Tn,planeRescale,StripCompactness.affineFootprint,mul_one,one_mul,
      setIntegral_const,smul_eq_mul,mul_comm] using h
  have hVol₀ : Tendsto (fun n ↦ volume.real (Tn n)) atTop (𝓝 0) := by
    have h : Tendsto (fun n ↦ (d n)^2*volume.real T) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
        (hd₀.pow 2).mul_const (volume.real T)
    exact h.congr (fun n ↦ (hVol n).symm)
  have hNativeMass : Tendsto (fun n ↦ ∫ z in Tn n, f n z) atTop (𝓝 0) := by
    simpa only [Tn,f,planeRescale,StripCompactness.affineFootprint] using
      native_interior_lens_zero_mass_original_footprint hTc
        (fun n ↦ (hd n).ne') (hMass T hTc hTZ)
  have hTotal : Tendsto (fun n ↦ volume.real (Tn n) + ∫ z in Tn n, f n z)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hVol₀.add hNativeMass
  have hPrepare : ∀ᶠ n in atTop,
      IntegrableOn (localContinuationDensity D' (w n) ∘ L) (Tn n) ∧
        (∫ z in Tn n, localContinuationDensity D' (w n) (L z)) =
          ∫ z in Tn n, f n z := by
    filter_upwards [hInside] with n hn
    have hEqAE : f n =ᵐ[volume.restrict (Tn n)] (localContinuationDensity D' (w n) ∘ L) :=
      ae_restrict_of_forall_mem (μ := volume) (hTnc n).measurableSet
        (fun z hz ↦ V.density n z (hn hz))
    refine ⟨((selected_shifted_bubble_density_control u σ shift n).1.integrableOn
      (s := Tn n)).congr hEqAE,?_⟩
    simpa only [Function.comp_def] using (integral_congr_ae hEqAE).symm
  obtain ⟨θ,hθ,hControl⟩ :=
    ContinuationLevelClass.exists_original_native_interior_disc_oscillation
      hω D' he heS (isCompact_closedBall q 1) hK
      (mem_closedBall_self zero_le_one) hx (half_pos hε)
  refine ⟨ball z₀ (r/2),mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds _ (half_pos hr)),?_⟩
  filter_upwards [hInside,hPrepare,hTotal.eventually (gt_mem_nhds hθ),
    (hVal z₀ hz₀).eventually (ball_mem_nhds x (half_pos hε))]
      with n hIn hPrep hSmall hNear y hy
  have hInt := hPrep.1
  have hSmall' : volume.real (Tn n) +
      (∫ z in Tn n, localContinuationDensity D' (w n) (L z)) < θ := by
    rw [hPrep.2]
    exact hSmall
  have hDisk : MapsTo L
      (closedBall (planeRescale (c n) (d n) z₀) (d n*r)) (V.win n) := by
    rw [← hTn n]
    exact hIn
  rw [hTn n] at hInt hSmall'
  have hY : planeRescale (c n) (d n) y ∈
      ball (planeRescale (c n) (d n) z₀) (d n*r/2) := by
    apply mem_ball.2
    rw [positive_plane_affine_dist (hd n)]
    simpa only [mul_div_assoc] using mul_lt_mul_of_pos_left (mem_ball.1 hy) (hd n)
  have hOsc := hControl (V.isOpen n)
    ((V.localStrip n).trans (inter_subset_right.trans ball_subset_closedBall))
    ((V.smooth n).of_le (by norm_num)) (V.confined n) (V.equation n)
    (mul_pos (hd n) hr) hDisk hInt hSmall'
    (planeRescale (c n) (d n) z₀) (mem_ball_self (half_pos (mul_pos (hd n) hr)))
    (planeRescale (c n) (d n) y) hY
  change dist x (w n (L (planeRescale (c n) (d n) y))) < ε
  calc
    dist x (w n (L (planeRescale (c n) (d n) y))) ≤
        dist x (w n (L (planeRescale (c n) (d n) z₀))) +
          dist (w n (L (planeRescale (c n) (d n) z₀)))
            (w n (L (planeRescale (c n) (d n) y))) := dist_triangle _ _ _
    _ < ε/2+ε/2 := add_lt_add (by rw [dist_comm]; exact mem_ball.1 hNear) hOsc
    _ = ε := add_halves ε

/-- Strengthen the already chosen original plane ghost readout on the
same clock. Its actual selected graph produces the open physical windows,
and radial order supplies every middle lens's clearance. -/
theorem cylindrical_selected_ordered_plane_ghosts_locally_uniform
    (hω : form.IsSymplectic) (D' : ContinuationData form) {G : Gauge}
    {q : R2} {K : Set M} (hK : IsCompact K)
    (hData : SelectedBubbleGraphInput hω.isNondegenerate D' G u σ shift (closedBall q 1) K)
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ shift n) closedStrip K)
    {e : R2 × M → W} (he : Isometry e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {c : ℕ → ℂ} (hc : Tendsto c atTop (𝓝 (LInv q)))
    {m : ℕ} (width : Fin (m+1) → ℕ → ℝ)
    (hw : ∀ k n, 0 < width k n) (hw₀ : ∀ k, Tendsto (width k) atTop (𝓝 0))
    (hRadial : ∀ i j, i < j → RadialBelow (width i) (width j))
    (hClear : ∀ᶠ n in atTop, ball (c n) (width (Fin.last m) n) ⊆ OpenC)
    (Z : InteriorNeckMiddleIndex m → Finset ℂ) {x y : M}
    (R : NativeInteriorOrderedMarkReadout (selectedBubbleWindowMap u σ shift) c width K x y Z)
    (hMass : ∀ k T, IsCompact T → T ⊆ (Z k : Set ℂ)ᶜ →
      Tendsto (fun n ↦ ∫ z in T, (width k.1 n)^2*selectedShiftedBubbleDensity u σ shift n
        (planeRescale (c n) (width k.1 n) z)) atTop (𝓝 0)) :
    ∀ k : InteriorNeckMiddleIndex m,
      TendstoLocallyUniformlyOn
        (fun n z ↦ selectedBubbleWindowMap u σ shift n
          (L (planeRescale (c n) (width k.1 n) z)))
        (fun _ ↦ R.mark k.1) atTop (Z k : Set ℂ)ᶜ := by
  obtain ⟨V⟩ := native_packed_plane_open_windows_of_selected_graph
    (D' := D') hData hConf hc (hw₀ (Fin.last m)) hClear
  intro k
  exact native_selected_occupied_plane_lens_locally_uniform hω D' hK he heS V
    (hw (Fin.last m)) (hw k.1) (hw₀ k.1)
    (hRadial _ _ (lt_of_le_of_ne (Fin.le_last _) k.2.2))
    (Z k) (R.confined k.1) (hMass k) (fun z hz ↦ R.ghost k z hz)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_selected_occupied_plane_lens_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_selected_occupied_plane_lens_locally_uniform

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_plane_ghosts_locally_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.cylindrical_selected_ordered_plane_ghosts_locally_uniform
