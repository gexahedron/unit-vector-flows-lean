module

public import JainFirst.Floer.AffineHarmonicMarkedReadback
public import JainFirst.PaperFaithful.Pearl2.JointSmoothConvergence
public import JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripSmooth
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! Full inherited half-strip convergence for the harmonic end selection. -/

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.CayleyEnds Floer.UnaryStrip

set_option backward.isDefEq.respectTransparency false

local notation "cayley" => fun w : ℂ ↦ (w - I) / (w + I)

namespace AffineEndRadii

/-- In a genuine affine gauge the complete strip length is carried by the
inverse dilation of its radius. The real center transforms by the same frame. -/
theorem chart_pullback_affine {n m : ℕ} {D : Domain n} {d : Domain m} {hn : 1 ≤ n}
    (R : AffineEndRadii D hn) (g : DiscAutomorphism) (f : BoundaryAffine)
    (hAffine : ∀ w : ℂ, 0 ≤ w.im →
      (outputFrame D).toFun (g.toFun ((outputFrame d).invFun (cayley w))) =
        cayley ((f.scale : ℂ) * w + (f.offset : ℂ)))
    (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    g.invFun ((R.chart i).toFun p) =
      d.puncture 0 * centeredStrip ((R.center i - f.offset) / f.scale) (R.radius i / f.scale) p := by
  let c := (R.center i - f.offset) / f.scale
  let ρ := R.radius i / f.scale
  let w := (c : ℂ) + (ρ : ℂ) * stripExp p.1 p.2
  have hρ : 0 < ρ := div_pos (R.radius_pos i) f.scale_pos
  have hw : 0 ≤ w.im := by
    dsimp only [w]
    simpa only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] using
      mul_nonneg hρ.le (stripExp_im_nonneg hp)
  have hC : cayley w ∈ closedDisc := (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).1
  have hZ := (outputFrame d).mapsTo_closed_inv hC
  have hW : (f.scale : ℂ) * w + (f.offset : ℂ) =
      (R.center i : ℂ) + (R.radius i : ℂ) * stripExp p.1 p.2 := by
    have he : (f.scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr f.scale_pos.ne'
    dsimp only [w,c,ρ]
    push_cast
    field_simp [he]
    ring
  have h := hAffine w hw
  rw [hW] at h
  have hy := congrArg (outputFrame D).invFun h
  rw [(outputFrame D).inverse.1 (g.mapsTo_closed hZ)] at hy
  change g.toFun ((outputFrame d).invFun (centeredStrip c ρ p)) = R.strip i p at hy
  have hCS : (outputFrame d).invFun (centeredStrip c ρ p) ∈ closedDisc := hZ
  rw [R.chart_apply i hp, ← hy, g.inverse.1 hCS, DomainTree.outputFrame_invFun_eq]

end AffineEndRadii

private abbrev ChartParameters := (ℂ × ℂ) × (ℂ × ℝ × ℝ)
private abbrev JetPoint := ChartParameters × (ℝ × ℝ)

private def stripUpper (q : JetPoint) : ℂ :=
  (q.1.2.2.1 : ℂ) + (q.1.2.2.2 : ℂ) * stripExp q.2.1 q.2.2

private def chartDenominator (q : JetPoint) : ℂ :=
  (stripUpper q + I) - (starRingEnd ℂ) q.1.1.2 * q.1.2.1 * (stripUpper q - I)

private def mobiusStrip (q : JetPoint) : ℂ :=
  q.1.1.1 * (q.1.2.1 * (stripUpper q - I) - q.1.1.2 * (stripUpper q + I)) / chartDenominator q

private theorem stripUpper_contDiff : ContDiff ℝ ∞ stripUpper := by
  have hc : ContDiff ℝ ∞ (fun q : JetPoint ↦ (q.1.2.2.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  have hr : ContDiff ℝ ∞ (fun q : JetPoint ↦ (q.1.2.2.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)))
  have he : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ stripExp p.1 p.2) := by
    simpa only [add_zero] using contDiff_stripExp_shift 0
  exact hc.add (hr.mul (he.comp contDiff_snd))

private theorem chartDenominator_contDiff : ContDiff ℝ ∞ chartDenominator := by
  have ha : ContDiff ℝ ∞ (fun q : JetPoint ↦ (starRingEnd ℂ) q.1.1.2) :=
    Complex.conjCLE.contDiff.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
  have hζ : ContDiff ℝ ∞ (fun q : JetPoint ↦ q.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  exact (stripUpper_contDiff.add contDiff_const).sub
    ((ha.mul hζ).mul (stripUpper_contDiff.sub contDiff_const))

private theorem mobiusStrip_contDiffOn : ContDiffOn ℝ ∞ mobiusStrip {q | chartDenominator q ≠ 0} := by
  have hu : ContDiff ℝ ∞ (fun q : JetPoint ↦ q.1.1.1) := contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have ha : ContDiff ℝ ∞ (fun q : JetPoint ↦ q.1.1.2) := contDiff_snd.comp (contDiff_fst.comp contDiff_fst)
  have hζ : ContDiff ℝ ∞ (fun q : JetPoint ↦ q.1.2.1) := contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  let U : Set JetPoint := {q | chartDenominator q ≠ 0}
  have hNum : ContDiffOn ℝ ∞ (fun q : JetPoint ↦ q.1.1.1 *
      (q.1.2.1 * (stripUpper q - I) - q.1.1.2 * (stripUpper q + I))) U :=
    (hu.mul ((hζ.mul (stripUpper_contDiff.sub contDiff_const)).sub
      (ha.mul (stripUpper_contDiff.add contDiff_const)))).contDiffOn
  have hDen : ContDiffOn ℝ ∞ chartDenominator U := chartDenominator_contDiff.contDiffOn
  have hNe : ∀ q ∈ U, chartDenominator q ≠ 0 := fun _ h ↦ h
  have hOpen : IsOpen U := isOpen_ne_fun chartDenominator_contDiff.continuous continuous_const
  unfold mobiusStrip
  intro q hq
  have hU := hOpen.mem_nhds hq
  exact (contDiffAt_complex_div ((hNum q hq).contDiffAt hU)
    ((hDen q hq).contDiffAt hU) (hNe q hq)).contDiffWithinAt

private theorem mobiusStrip_eq (u a ζ : ℂ) (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) (hFrac : 1 - (starRingEnd ℂ) a * (ζ * centeredStrip c ρ p) ≠ 0) :
    mobiusStrip (((u,a),(ζ,c,ρ)),p) =
      Floer.V4.fractionalLinear ((u,a), ζ * centeredStrip c ρ p) := by
  let w := (c : ℂ) + (ρ : ℂ) * stripExp p.1 p.2
  have hw : 0 ≤ w.im := by
    dsimp only [w]
    simpa only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] using
      mul_nonneg hρ.le (stripExp_im_nonneg hp)
  have hI := add_I_ne_zero_of_im_nonneg hw
  change 1 - (starRingEnd ℂ) a * (ζ * ((w-I)/(w+I))) ≠ 0 at hFrac
  have hDen : (w+I) - (starRingEnd ℂ) a * ζ * (w-I) ≠ 0 := by
    have hEq : (w+I) - (starRingEnd ℂ) a * ζ * (w-I) =
        (1 - (starRingEnd ℂ) a * (ζ * ((w-I)/(w+I)))) * (w+I) := by
      field_simp [hI]
    rw [hEq]
    exact mul_ne_zero hFrac hI
  let Z := (w-I)/(w+I)
  change u * (ζ * (w-I) - a * (w+I)) / ((w+I) - (starRingEnd ℂ) a * ζ * (w-I)) =
    u * ((ζ * Z - a) / (1 - (starRingEnd ℂ) a * (ζ * Z)))
  dsimp only [Z]
  field_simp [hI, hDen, hFrac]

set_option maxHeartbeats 1300000 in
/-- A moving centered strip and a relative automorphism tending to the
identity converge jointly in all within-jets on its full closed half-strip. -/
private theorem centeredStrip_tendsto_jets (f : ℕ → DiscAutomorphism) (u a ζ : ℕ → ℂ) (c ρ : ℕ → ℝ)
    (ζ₀ : ℂ) (c₀ ρ₀ : ℝ) (hρ : ∀ k, 0 < ρ k) (hρ₀ : 0 < ρ₀)
    (hDisc : ∀ k p, p ∈ closedStrip → ζ k * centeredStrip (c k) (ρ k) p ∈ closedDisc)
    (ha : ∀ k, ‖a k‖ < 1)
    (hform : ∀ k, EqOn (f k).toFun (fun z ↦ Floer.V4.fractionalLinear ((u k,a k),z)) closedDisc)
    (hCoef : Tendsto (fun k ↦ (u k,a k)) atTop (𝓝 ((1 : ℂ), (0 : ℂ))))
    (hζ : Tendsto ζ atTop (𝓝 ζ₀)) (hc : Tendsto c atTop (𝓝 c₀)) (hr : Tendsto ρ atTop (𝓝 ρ₀))
    (out : Bool) (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ endHalfStrip out) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r (fun p ↦ (f k).toFun (ζ k * centeredStrip (c k) (ρ k) p)) (endHalfStrip out))
      (iteratedFDerivWithin ℝ r (fun p ↦ ζ₀ * centeredStrip c₀ ρ₀ p) (endHalfStrip out)) atTop K := by
  let Q (k : ℕ) : ChartParameters := ((u k,a k),(ζ k,c k,ρ k))
  let Q₀ : ChartParameters := ((1,0),(ζ₀,c₀,ρ₀))
  let S := endHalfStrip out
  let U : Set JetPoint := {q | chartDenominator q ≠ 0}
  have hQ : Tendsto Q atTop (𝓝 Q₀) := hCoef.prodMk_nhds (hζ.prodMk_nhds (hc.prodMk_nhds hr))
  have hU : IsOpen U := isOpen_ne_fun chartDenominator_contDiff.continuous continuous_const
  have hKU : ∀ p ∈ K, (Q₀,p) ∈ U := by
    intro p hp
    change chartDenominator (Q₀,p) ≠ 0
    simp only [chartDenominator,Q₀, map_zero,zero_mul,sub_zero]
    apply add_I_ne_zero_of_im_nonneg
    change 0 ≤ ((c₀ : ℂ) + (ρ₀ : ℂ) * stripExp p.1 p.2).im
    simpa only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] using
      mul_nonneg hρ₀.le (stripExp_im_nonneg (hKS hp).2)
  have ht := PaperFaithful.Pearl2.FirstUnaryMarkCollision.joint_smooth_iteratedFDerivWithin_tendstoUniformlyOn
    hU mobiusStrip_contDiffOn hQ (uniqueDiffOn_endHalfStrip out) hK hKS hKU r
  refine (ht.congr (Eventually.of_forall fun k p hp ↦ ?_)).congr_right (fun p hp ↦ ?_)
  · apply iteratedFDerivWithin_congr _ (hKS hp) r
    intro q hq
    have hD := hDisc k q hq.2
    have hDen := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.1 hD) (ha k)
    exact (mobiusStrip_eq (u k) (a k) (ζ k) (c k) (hρ k) hq.2 hDen).trans (hform k hD).symm
  · apply iteratedFDerivWithin_congr _ (hKS hp) r
    intro q hq
    have h := mobiusStrip_eq 1 0 ζ₀ c₀ hρ₀ hq.2 (by simp)
    simpa only [Q₀,Floer.V4.fractionalLinear,map_zero,zero_mul,sub_zero,div_one,one_mul] using h

set_option maxHeartbeats 1600000 in
/-- All-order convergence of the actual harmonic half-strips in any rescaling
with the same stable marked component limit. The source representatives of
the exact affine maps may move. -/
theorem harmonicEndCharts_jets_tendsto_of_affine_readback {n m l : ℕ}
    (ds : ℕ → Domain n) (d : Domain m) (es : ℕ → Domain l) (hn : 2 ≤ n) (hm : 2 ≤ m)
    (ψ φ : ℕ → DiscAutomorphism) (f : ℕ → BoundaryAffine)
    (π : Fin (n + 1) → Fin (m + 1)) (hπ : Surjective π) (h0 : π 0 = 0)
    (hψ : ∀ j, Tendsto (fun k ↦ (ψ k).invFun ((ds k).puncture j)) atTop (𝓝 (d.puncture (π j))))
    (hφ : ∀ j, Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture j)) atTop (𝓝 (d.puncture (π j))))
    (hOut : ∀ k, (ψ k).toFun ((es k).puncture 0) = (ds k).puncture 0)
    (hAffine : ∀ k (w : ℂ), 0 ≤ w.im →
      (outputFrame (ds k)).toFun ((ψ k).toFun ((outputFrame (es k)).invFun (cayley w))) =
        cayley (((f k).scale : ℂ) * w + ((f k).offset : ℂ)))
    (i : Fin (n + 1)) (hi : ∀ j, π j = π i → j = i) (hi0 : i = 0 ↔ π i = 0)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ endHalfStrip (decide (i = 0))) (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r
        (fun p ↦ (φ k).invFun (((harmonicAffineEndRadii (ds k) hn).chart i).toFun p))
        (endHalfStrip (decide (i = 0))))
      (iteratedFDerivWithin ℝ r ((harmonicAffineEndRadii d hm).chart (π i)).toFun
        (endHalfStrip (decide (i = 0)))) atTop K := by
  let b (k : ℕ) := (f k).offset
  let s (k : ℕ) := (f k).scale
  let z (k : ℕ) := (es k).puncture 0
  let z₀ := d.puncture 0
  let R (k : ℕ) := harmonicAffineEndRadii (ds k) hn
  let R₀ := harmonicAffineEndRadii d hm
  let C (k : ℕ) := ((R k).center i - b k) / s k
  let ρ (k : ℕ) := (R k).radius i / s k
  have hz : Tendsto z atTop (𝓝 z₀) := by
    have H := hψ 0
    rw [h0] at H
    have he (k : ℕ) : (ψ k).invFun ((ds k).puncture 0) = z k := by
      rw [← hOut k, (ψ k).inverse.1 (sphere_subset_closedBall ((es k).puncture_mem_discBoundary 0))]
    simpa only [he] using H
  have hRead (j : Fin (n+1)) : Tendsto (fun k ↦ affineReadbackMark (ds k) (s k) (b k) j) atTop
      (𝓝 (affineReadbackMark d 1 0 (π j))) := by
    have hnz : z₀ ≠ 0 := by
      have H : ‖z₀‖ = 1 := (mem_sphere_zero_iff_norm.1 (d.puncture_mem_discBoundary 0))
      exact fun h ↦ zero_ne_one (by simpa only [h,norm_zero] using H)
    have h := (hz.inv₀ hnz).mul (hψ j)
    have he (k : ℕ) := affineReadbackMark_eq_pullback (ds k) (es k) (ψ k) (f k) (hOut k) (hAffine k) j
    simpa only [s,b,affineReadbackMark_one_zero,DomainTree.outputFrame_toFun_eq,he,z,z₀] using h
  have hCR : Tendsto C atTop (𝓝 (R₀.center (π i))) ∧ Tendsto ρ atTop (𝓝 (R₀.radius (π i))) := by
    cases i using Fin.cases with
    | zero =>
      have hs : ∀ j, π j = 0 → j = 0 := fun j hj ↦ hi j (hj.trans h0.symm)
      rw [h0]
      exact harmonicAffineEndRadii_output_readback_tendsto ds d hn hm s b (fun k ↦ (f k).scale_pos) π hπ h0 hs hRead
    | succ i =>
      obtain ⟨j,hj⟩ := Fin.exists_succ_eq_of_ne_zero (fun h ↦ i.succ_ne_zero (hi0.mpr h))
      have ht := hRead i.succ
      rw [← hj] at ht ⊢
      exact ⟨affineReadback_finiteCoordinate_tendsto ds d s b i j ht,
        harmonicAffineEndRadii_input_div_tendsto ds d hn hm i j s b (fun k ↦ (f k).scale_pos) π hπ hj.symm hi hRead⟩
  let g (k : ℕ) := (ψ k).trans (φ k).symm
  let idx (j : Fin 3) : Fin (m+1) := ⟨j.val,j.isLt.trans_le (by omega)⟩
  have hidx : Injective idx := fun _ _ h ↦ Fin.ext (congrArg (fun i : Fin (m+1) ↦ i.val) h)
  choose j hj using fun a : Fin 3 ↦ hπ (idx a)
  let x (k : ℕ) (a : Fin 3) := (ψ k).invFun ((ds k).puncture (j a))
  let y (k : ℕ) (a : Fin 3) := (φ k).invFun ((ds k).puncture (j a))
  let marks (a : Fin 3) := d.puncture (idx a)
  have hcd (k : ℕ) (a : Fin 3) : (ds k).puncture (j a) ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary (j a))
  have hx (a : Fin 3) : Tendsto (fun k ↦ x k a) atTop (𝓝 (marks a)) := by simpa only [x,marks,hj] using hψ (j a)
  have hy (a : Fin 3) : Tendsto (fun k ↦ y k a) atTop (𝓝 (marks a)) := by simpa only [y,marks,hj] using hφ (j a)
  have hg (k : ℕ) (a : Fin 3) : (g k).toFun (x k a) = y k a := by
    change (φ k).invFun ((ψ k).toFun ((ψ k).invFun ((ds k).puncture (j a)))) = y k a
    rw [(ψ k).inverse.2 (hcd k a)]
  choose u a ha hform using fun k ↦ Floer.V4.exists_fractionalLinear (g k)
  have hf := Floer.V4.tendsto_fractionalLinear_coefficients g x y marks
    ((Floer.V4.polygonDomain_puncture_injective d).comp hidx) hx hy
    (fun k a ↦ (ψ k).mapsTo_closed_inv (hcd k a)) hg u a ha hform
  have hpull (k : ℕ) (p : ℝ × ℝ) (hp : p ∈ closedStrip) :
      (ψ k).invFun (((R k).chart i).toFun p) = z k * centeredStrip (C k) (ρ k) p :=
    (R k).chart_pullback_affine (ψ k) (f k) (hAffine k) i hp
  have hdisk (k : ℕ) (p : ℝ × ℝ) (hp : p ∈ closedStrip) : z k * centeredStrip (C k) (ρ k) p ∈ closedDisc := by
    rw [← DomainTree.outputFrame_invFun_eq (es k)]
    exact (outputFrame (es k)).mapsTo_closed_inv
      (centeredStrip_closed_ne_one _ (div_pos ((R k).radius_pos i) (f k).scale_pos) hp).1
  have ht := centeredStrip_tendsto_jets g u a z C ρ z₀ (R₀.center (π i)) (R₀.radius (π i))
    (fun k ↦ div_pos ((R k).radius_pos i) (f k).scale_pos) (R₀.radius_pos (π i)) hdisk ha hform
    hf hz hCR.1 hCR.2 (decide (i = 0)) K hK hKS r
  refine (ht.congr (Eventually.of_forall fun k p hp ↦ ?_)).congr_right (fun p hp ↦ ?_)
  · apply iteratedFDerivWithin_congr _ (hKS hp) r
    intro q hq
    have hqD := (((R k).chart i).mapsTo_surface hq).1
    change (g k).toFun (z k * centeredStrip (C k) (ρ k) q) = (φ k).invFun (((R k).chart i).toFun q)
    rw [← hpull k q hq.2]
    change (φ k).invFun ((ψ k).toFun ((ψ k).invFun (((R k).chart i).toFun q))) =
      (φ k).invFun (((R k).chart i).toFun q)
    rw [(ψ k).inverse.2 hqD]
  · apply iteratedFDerivWithin_congr _ (hKS hp) r
    intro q hq
    rw [R₀.chart_apply (π i) hq.2]
    exact (DomainTree.outputFrame_invFun_eq d _).symm

end JainFirst.NativeInterface.V2.MarkedAffineSplice

