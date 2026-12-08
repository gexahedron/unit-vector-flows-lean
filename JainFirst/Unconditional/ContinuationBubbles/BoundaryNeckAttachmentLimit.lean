module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentEstimate
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentLimit

/-! A checked chart-confined boundary neck identifies its two actual
attaching values. The power estimate is obtained from the same graph
equation and evaluated on matching original and rescaled cuts. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology Real

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}

local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "HP" => boundaryHalfPlane

/-- On an actual small adapted chart, the common sequence's outer
boundary samples and inner normalized samples have the same attaching
limit. The logarithmic length of the neck is unrestricted. -/
theorem exists_boundary_attachment_of_chart_confined_neck
    (hT : form.Tames J) {n : ℕ}
    (ψ : PartialDiffeomorph I 𝓘(ℝ,BoundaryCoordinates n) M (BoundaryCoordinates n) ∞)
    {K : Set (BoundaryCoordinates n)} (hK : IsCompact K) (hKW : K ⊆ ψ.target)
    (hStd : ∀ z ∈ ψ.target ∩ (boundaryPlane n : Set (BoundaryCoordinates n)),
      J.chartPushforward ψ.toOpenPartialHomeomorph z = boundaryStandardComplex n)
    (hStdTame : ∀ z ∈ K, ∀ v,
      (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ stripEndSymplecticForm n v
        (J.chartPushforward ψ.toOpenPartialHomeomorph z v)) :
    ∃ δ > 0, ∀ {u : ℕ → ℂ → M} {z₀ : ℕ → ℂ} {ε ρ : ℕ → ℝ}
      {a b : ℝ}, 0 < a → 0 < b →
      (∀ i, 0 < ε i) → (∀ i, 0 < ρ i) → Tendsto (fun i ↦ ε i / ρ i) atTop (𝓝 0) →
      (∀ i, (z₀ i).im = 0) →
      (∀ᶠ i in atTop, ∃ O : Set ℂ,
        IsOpen O ∧ ContMDiffOn Ic I 3 (u i) (HP ∩ O) ∧
        MapsTo (u i) (HP ∩ O) ψ.source ∧
        boundaryNeckHalfAnnulus (z₀ i) (a * ε i) (ρ i * b) ⊆ O ∧
        MapsTo (ψ ∘ u i) (boundaryNeckHalfAnnulus (z₀ i) (a * ε i) (ρ i * b)) K ∧
        (∀ z ∈ O, z.im = 0 → ψ (u i z) ∈ boundaryPlane n) ∧
        (∀ z ∈ HP ∩ O, mfderivWithin Ic I (u i) HP z Complex.I =
          J (u i z) (mfderivWithin Ic I (u i) HP z (1 : ℂ))) ∧
        (∫ z in boundaryNeckHalfAnnulus (z₀ i) (a * ε i) (ρ i * b),
          boundaryAreaDensity form (u i) HP z) < δ) →
      ∀ {parent child : ℝ → M} {p q : M},
      Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p) →
      Tendsto child atTop (𝓝 q) →
      (∀ t ∈ Ioo 0 (2*b/3), Tendsto (fun i ↦ u i (z₀ i + ((ρ i * t : ℝ) : ℂ))) atTop (𝓝 (parent t))) →
      (∀ R ≥ 2*a, Tendsto (fun i ↦ u i (z₀ i + ((ε i * R : ℝ) : ℂ)))
        atTop (𝓝 (child R))) →
      p = q := by
  obtain ⟨δ,hδ,C,hC,γ,hγ,hEstimate⟩ := exists_boundary_neck_power_estimate
    hT ψ hK hKW hStd hStdTame
  refine ⟨δ,hδ,?_⟩
  intro u z₀ ε ρ a b ha hb he hρ hRatio hz₀ hNeck parent child p q
    hParent hChild hOuter hInner
  let K₀ := ψ.symm '' K
  have hK₀ : IsClosed K₀ := (hK.image_of_continuousOn
    (ψ.symm.contMDiffOn.continuousOn.mono hKW)).isClosed
  have hK₀source : K₀ ⊆ ψ.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact ψ.map_target (hKW hz)
  have hCutOrder {R t : ℝ} (ht : 0 < t) : ∀ᶠ i in atTop, ε i * R ≤ ρ i * t := by
    have h : Tendsto (fun i ↦ (ε i / ρ i) * R) atTop (𝓝 0) := by
      simpa only [zero_mul] using hRatio.mul_const R
    filter_upwards [h.eventually (Iio_mem_nhds ht)] with i hh
    rw [show ε i / ρ i * R = (ε i * R)/ρ i by ring] at hh
    simpa only [mul_comm t (ρ i)] using ((div_lt_iff₀ (hρ i)).1 hh).le
  have hRays (i : ℕ) {r : ℝ} (hr : 0 ≤ r) :
      0 ≤ (z₀ i + (r : ℂ)).im ∧ ‖z₀ i + (r : ℂ) - z₀ i‖ = r := by
    constructor
    · simp [hz₀ i]
    · rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
  have hCar (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) (R : ℝ) (hR : 2*a ≤ R) :
      ∀ᶠ i in atTop, u i (z₀ i + ((ρ i*t : ℝ) : ℂ)) ∈ K₀ ∧
        u i (z₀ i + ((ε i*R : ℝ) : ℂ)) ∈ K₀ := by
    filter_upwards [hCutOrder (R := R) ht.1,hNeck] with i ho hi
    obtain ⟨O,_,_,huψ,hAnn,huK,_,_,_⟩ := hi
    have hLift (z : ℂ) (hz : z ∈ boundaryNeckHalfAnnulus (z₀ i) (a*ε i) (ρ i*b)) :
        u i z ∈ K₀ :=
      ⟨ψ (u i z),huK hz,ψ.left_inv (huψ ⟨hz.1,hAnn hz⟩)⟩
    have hLo : a*ε i ≤ ε i*R := by
      nlinarith [mul_le_mul_of_nonneg_left (show a ≤ R by linarith) (he i).le]
    have hHi : ρ i*t ≤ ρ i*b := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (hρ i).le
    obtain ⟨hoy,hor⟩ := hRays i (mul_nonneg (hρ i).le ht.1.le)
    obtain ⟨hiy,hir⟩ := hRays i (mul_nonneg (he i).le (show 0 ≤ R by linarith))
    exact ⟨hLift _ ⟨hoy, by rw [hor]; exact ⟨hLo.trans ho,hHi⟩⟩,
      hLift _ ⟨hiy, by rw [hir]; exact ⟨hLo,ho.trans hHi⟩⟩⟩
  have hPV (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) : parent t ∈ K₀ :=
    hK₀.mem_of_tendsto (hOuter t ht) ((hCar t ht (2*a) le_rfl).mono fun _ hn ↦ hn.1)
  have hQV (R : ℝ) (hR : 2*a ≤ R) : child R ∈ K₀ :=
    hK₀.mem_of_tendsto (hInner R hR)
      ((hCar (b/3) ⟨by positivity,by linarith⟩ R hR).mono fun _ hn ↦ hn.2)
  have hNear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (2*b/3) :=
    Ioo_mem_nhdsGT (by positivity : 0 < 2*b/3)
  have hp := hK₀source (hK₀.mem_of_tendsto hParent (hNear.mono hPV))
  have hq := hK₀source (hK₀.mem_of_tendsto hChild ((eventually_ge_atTop (2*a)).mono hQV))
  have hψAt {x : M} (hx : x ∈ ψ.source) : ContinuousAt ψ x :=
    ψ.contMDiffOn.continuousOn.continuousAt (ψ.open_source.mem_nhds hx)
  apply ψ.injOn hp hq
  refine interior_attachment_of_power_decay_neck (a := a) (b := b) (C := C*√δ) hb hγ
    ((hψAt hp).tendsto.comp hParent) ((hψAt hq).tendsto.comp hChild)
    (fun t ht ↦ ((hψAt (hK₀source (hPV t ht))).tendsto.comp (hOuter t ht)))
    (fun R hR ↦ ((hψAt (hK₀source (hQV R hR))).tendsto.comp (hInner R hR))) ?_
  intro R hR t ht
  have hR0 : 0 < R := by linarith
  filter_upwards [hNeck,hCutOrder (R := R) ht.1] with i hi hSmall'
  obtain ⟨O,hO,hu,huψ,hAnn,huK,hTrace,hCR,hArea⟩ := hi
  have hOuterMem : z₀ i + ((ρ i*t : ℝ) : ℂ) ∈
      boundaryNeckHalfAnnulus (z₀ i) (ε i*R) (ρ i*t) := by
    have hh : ‖z₀ i + ((ρ i*t : ℝ) : ℂ) - z₀ i‖ = ρ i*t := by
      rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (hρ i) ht.1)]
    refine ⟨by simp [hz₀ i], ?_, ?_⟩
    · rw [hh]; exact hSmall'
    · rw [hh]
  have hInnerMem : z₀ i + ((ε i * R : ℝ) : ℂ) ∈ boundaryNeckHalfAnnulus (z₀ i) (ε i*R) (ρ i*t) := by
    have hh : ‖z₀ i + ((ε i * R : ℝ) : ℂ) - z₀ i‖ = ε i * R := by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos (he i) hR0)]
    refine ⟨by simp [hz₀ i], ?_, ?_⟩
    · rw [hh]
    · rw [hh]; exact hSmall'
  have hR₁ : 2 * (a * ε i) ≤ ε i * R := by nlinarith [mul_le_mul_of_nonneg_left hR (he i).le]
  have hR₂ : 3 * (ρ i*t) ≤ 2 * (ρ i*b) := by
    nlinarith [mul_le_mul_of_nonneg_left (show 3*t ≤ 2*b by linarith [ht.2]) (hρ i).le]
  have hh := hEstimate hO hu huψ (mul_pos ha (he i)) (hz₀ i)
    hAnn huK hTrace hCR hArea hR₁ hR₂ _ hOuterMem _ hInnerMem
  have hCancel : 2 * (a * ε i) / (ε i * R) = 2 * a / R := by
    field_simp [(he i).ne',hR0.ne']
  have hCancel' : 3 * (ρ i * t) / (2 * (ρ i * b)) = 3 * t / (2 * b) := by
    field_simp [(hρ i).ne',hb.ne']
  rw [hCancel,hCancel'] at hh
  rw [dist_eq_norm]
  refine hh.trans ?_
  have hPowers : 0 ≤ (2*a/R)^γ + (3*t/(2*b))^γ :=
    add_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (div_nonneg (mul_nonneg zero_le_three ht.1.le) (mul_nonneg zero_le_two hb.le)) _)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hArea.le) hC.le) hPowers

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_boundary_attachment_of_chart_confined_neck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_boundary_attachment_of_chart_confined_neck
