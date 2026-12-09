module

public import JainFirst.NativeInterface.V2.OneNodeInheritedEnds
public import JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-!
# Once-punctured cap domains (Seidel's half-plane `H`) for the ends of a polygon

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g (the half-plane operator `D_{H,γ}` of
Lemma 11.11) and (11.39) (orientation operators): an end of a polygon is capped by a disc with ONE
boundary puncture carrying a strip-like end. Here every cap lives in the same closed unit disc as the
polygon `d`, in the same coordinates, so that gluing a cap to an end fills the polygon puncture back in.

* `capDomain θ`: the closed disc with the single boundary puncture `exp (iθ)` (`PolygonDomain 0`).
* `StripLikeEnd.reflectEnd`: an input-type end (`s → +∞`) read backwards, `(s, t) ↦ (-s, 1 - t)`
  (a holomorphic change `w ↦ -w + i` of strip coordinates), as the output-type end of a domain with the
  same puncture. The two sides are exchanged.
* For `R : AffineEndRadii d hn` (the end radii of the polygon):
  - `R.inputCapDomain = capDomain (d.angle 0)` (surface `D̄ \ {ζ₀}`) and, for every end `i`,
    `R.inputCapEnd i`, whose chart is `R.strip i` on `{s ≤ 0}` (`inputCapEnd_apply`). For an input end
    `i ≠ 0` this is the extension of the polygon's own end chart `R.chart i` (`R.strip i` on `{s ≥ 0}`) to
    the other half strip; the cap core contains `ζ_i` as an ordinary boundary point.
  - `R.outputCapDomain = capDomain (d.angle 1)` (surface `D̄ \ {ζ₁}`) and `R.outputCapEnd`, whose chart is
    `(s, t) ↦ R.strip 0 (-s, 1 - t)` on `{s ≤ 0}` (`outputCapEnd_apply`): the polygon's output chart
    `R.strip 0` on `{s ≤ 0}` is extended to `{s ≥ 0}`, which converges to `ζ₁` (the output anchor is the
    first input), and reflected.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.Floer.CayleyEnds
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.NativeInterface.V2.MarkedAffineSplice

/-- **The once-punctured cap domain**: the closed disc with the single boundary puncture `exp (iθ)`. -/
@[expose] def capDomain (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ < 2 * Real.pi) : PolygonDomain 0 where
  angle _ := θ
  angle_nonneg _ := h₀
  angle_lt _ := h₁
  ordered := fun i j h ↦ by fin_cases i; fin_cases j; exact absurd h (lt_irrefl _)

theorem capDomain_puncture (θ : ℝ) (h₀ : 0 ≤ θ) (h₁ : θ < 2 * Real.pi) (i : Fin 1) :
    (capDomain θ h₀ h₁).puncture i = Complex.exp ((θ : ℂ) * Complex.I) := rfl

theorem mem_capDomain_surface {θ : ℝ} {h₀ : 0 ≤ θ} {h₁ : θ < 2 * Real.pi} {z : ℂ} :
    z ∈ (capDomain θ h₀ h₁).surface ↔ z ∈ closedDisc ∧ z ≠ Complex.exp ((θ : ℂ) * Complex.I) := by
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun he ↦ h ⟨0, by rw [capDomain_puncture]; exact he.symm⟩⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, fun ⟨i, he⟩ ↦ h (by rw [← he, capDomain_puncture])⟩

/-- The reflection `(s, t) ↦ (-s, 1 - t)` of strip coordinates (the rotation `w ↦ -w + i`). -/
@[expose] def stripReflect (p : ℝ × ℝ) : ℝ × ℝ := (-p.1, 1 - p.2)

theorem stripReflect_eq : stripReflect = fun p ↦ ((0 : ℝ), (1 : ℝ)) - p := by
  funext p
  ext <;> simp [stripReflect]

@[simp] theorem stripReflect_apply (p : ℝ × ℝ) : stripReflect p = (-p.1, 1 - p.2) := rfl

theorem stripReflect_stripReflect (p : ℝ × ℝ) : stripReflect (stripReflect p) = p := by
  simp [stripReflect]

theorem contDiff_stripReflect : ContDiff ℝ ∞ stripReflect := by
  rw [stripReflect_eq]
  exact contDiff_const.sub contDiff_id

theorem stripReflect_mem_endHalfStrip {p : ℝ × ℝ} (hp : p ∈ endHalfStrip true) :
    stripReflect p ∈ endHalfStrip false := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨by simpa using h1, by simp only [stripReflect_apply]; linarith, by
    simp only [stripReflect_apply]; linarith⟩

theorem stripReflect_mem_endHalfStrip' {p : ℝ × ℝ} (hp : p ∈ endHalfStrip false) :
    stripReflect p ∈ endHalfStrip true := by
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨by simpa using h1, by simp only [stripReflect_apply]; linarith, by
    simp only [stripReflect_apply]; linarith⟩

theorem stripReflect_mem_closedStrip {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    stripReflect p ∈ closedStrip := by
  obtain ⟨h2, h3⟩ := hp
  exact ⟨by simp only [stripReflect_apply]; linarith, by simp only [stripReflect_apply]; linarith⟩

theorem stripReflect_image_endHalfStrip :
    stripReflect '' endHalfStrip true = endHalfStrip false := by
  ext p
  refine ⟨?_, fun hp ↦ ⟨stripReflect p, stripReflect_mem_endHalfStrip' hp,
    stripReflect_stripReflect p⟩⟩
  rintro ⟨q, hq, rfl⟩
  exact stripReflect_mem_endHalfStrip hq

theorem stripReflect_mem_interior {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip true)) :
    stripReflect p ∈ interior (endHalfStrip false) := by
  rw [mem_interior_endHalfStrip_iff] at hp ⊢
  obtain ⟨h1, h2, h3⟩ := hp
  refine ⟨by simpa using h1, by simp only [stripReflect_apply]; linarith, by
    simp only [stripReflect_apply]; linarith⟩

theorem fderiv_stripReflect (p : ℝ × ℝ) (v : ℝ × ℝ) :
    fderiv ℝ stripReflect p v = (-v.1, -v.2) := by
  have h : HasFDerivAt stripReflect (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := by
    rw [stripReflect_eq]
    exact (hasFDerivAt_id p).const_sub _
  rw [h.fderiv]
  rfl

/-- Near a puncture of `d`, the surface of any domain whose puncture is the same point is inside the
surface of `d`. -/
theorem eventually_mem_surface_of_puncture {n m : ℕ} {d : PolygonDomain n} {e : PolygonDomain m}
    {i : Fin (n + 1)} {j : Fin (m + 1)} (hmark : e.puncture j = d.puncture i) :
    ∀ᶠ z in 𝓝[e.surface] (e.puncture j), z ∈ d.surface := by
  let T : Set ℂ := range d.puncture \ {d.puncture i}
  have hT : IsClosed T := ((finite_range d.puncture).subset sdiff_subset).isClosed
  have hiT : e.puncture j ∉ T := by simp [T, hmark]
  filter_upwards [nhdsWithin_le_nhds (hT.isOpen_compl.mem_nhds hiT), self_mem_nhdsWithin]
    with z hzT hz
  refine ⟨hz.1, ?_⟩
  rintro ⟨k, hk⟩
  by_cases hki : d.puncture k = d.puncture i
  · exact hz.2 ⟨j, by rw [hmark, ← hki, hk]⟩
  · exact hzT ⟨⟨k, hk⟩, fun h ↦ hki (hk.trans h)⟩

variable {n m : ℕ} {d : PolygonDomain n} {e : PolygonDomain m} {i : Fin (n + 1)}

private theorem endHalfStrip_zero : endHalfStrip (decide ((0 : Fin (m + 1)) = 0)) = endHalfStrip true := by
  simp

private theorem endHalfStrip_ne_zero (hi : i ≠ 0) :
    endHalfStrip (decide (i = 0)) = endHalfStrip false := by
  simp [hi]

private theorem endFilter_zero : endFilter (decide ((0 : Fin (m + 1)) = 0)) = atBot := by
  simp [endFilter]

private theorem endFilter_ne_zero (hi : i ≠ 0) : endFilter (decide (i = 0)) = atTop := by
  simp [endFilter, hi]

/-- **Reflection of an input end** into the output end of a domain with the same puncture. -/
@[expose] def reflectEnd (A : StripLikeEnd d i) (hi : i ≠ 0) (hmark : e.puncture 0 = d.puncture i)
    (hmap : MapsTo (A.toFun ∘ stripReflect) (endHalfStrip true) e.surface) : StripLikeEnd e 0 where
  toFun := A.toFun ∘ stripReflect
  smooth := by
    rw [endHalfStrip_zero]
    have hA := A.smooth
    rw [endHalfStrip_ne_zero hi] at hA
    exact hA.comp contDiff_stripReflect.contDiffOn (fun _ hp ↦ stripReflect_mem_endHalfStrip hp)
  inj := by
    rw [endHalfStrip_zero]
    intro p hp q hq h
    have hA := A.inj
    rw [endHalfStrip_ne_zero hi] at hA
    have := hA (stripReflect_mem_endHalfStrip hp) (stripReflect_mem_endHalfStrip hq) h
    rw [← stripReflect_stripReflect p, this, stripReflect_stripReflect]
  boundary := by
    rw [endHalfStrip_zero]
    intro p hp ht
    have hb := A.boundary (stripReflect p)
      ((endHalfStrip_ne_zero hi).symm ▸ stripReflect_mem_endHalfStrip hp)
    refine hb ?_
    rcases ht with h | h
    · right
      simp [h]
    · left
      simp [h]
  mapsTo_surface := by
    rw [endHalfStrip_zero]
    exact hmap
  mapsTo_interior := by
    rw [endHalfStrip_zero]
    intro p hp
    exact A.mapsTo_interior _ ((endHalfStrip_ne_zero hi).symm ▸ stripReflect_mem_interior hp)
  conformal := by
    rw [endHalfStrip_zero]
    intro p hp
    have hq : stripReflect p ∈ interior (endHalfStrip (decide (i = 0))) :=
      (endHalfStrip_ne_zero hi).symm ▸ stripReflect_mem_interior hp
    have hA : DifferentiableAt ℝ A.toFun (stripReflect p) :=
      (A.smooth.contDiffAt (mem_interior_iff_mem_nhds.mp hq)).differentiableAt (by simp)
    have hR : DifferentiableAt ℝ stripReflect p :=
      contDiff_stripReflect.contDiffAt.differentiableAt (by simp)
    rw [fderiv_comp p hA hR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fderiv_stripReflect, fderiv_stripReflect]
    have hc := A.conformal _ hq
    have h1 : fderiv ℝ A.toFun (stripReflect p) (-(0 : ℝ), -(1 : ℝ)) =
        -fderiv ℝ A.toFun (stripReflect p) (0, 1) := by
      rw [← map_neg]
      simp
    have h2 : fderiv ℝ A.toFun (stripReflect p) (-(1 : ℝ), -(0 : ℝ)) =
        -fderiv ℝ A.toFun (stripReflect p) (1, 0) := by
      rw [← map_neg]
      simp
    rw [h1, h2, hc, mul_neg]
  tendsTo_puncture := by
    rw [endFilter_zero, hmark, Metric.tendstoUniformlyOn_iff]
    have hA := A.tendsTo_puncture
    rw [endFilter_ne_zero hi, Metric.tendstoUniformlyOn_iff] at hA
    intro ε hε
    filter_upwards [tendsto_neg_atBot_atTop.eventually (hA ε hε)] with s hs t ht
    exact hs (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  neighborhood := by
    rw [endHalfStrip_zero, image_comp, stripReflect_image_endHalfStrip, hmark]
    have hN := A.neighborhood
    rw [endHalfStrip_ne_zero hi] at hN
    have hloc := eventually_mem_surface_of_puncture (d := d) (e := e) (j := 0) hmark
    rw [hmark] at hloc
    obtain ⟨U, hUo, hUp, hUS⟩ := mem_nhdsWithin.mp hN
    rw [Filter.Eventually, mem_nhdsWithin] at hloc
    obtain ⟨V, hV, hVp, hVS⟩ := hloc
    exact mem_nhdsWithin.mpr ⟨U ∩ V, hUo.inter hV, ⟨hUp, hVp⟩, fun z hz ↦
      hUS ⟨hz.1.1, hVS ⟨hz.1.2, hz.2⟩⟩⟩

theorem reflectEnd_apply (A : StripLikeEnd d i) (hi : i ≠ 0) (hmark : e.puncture 0 = d.puncture i)
    (hmap : MapsTo (A.toFun ∘ stripReflect) (endHalfStrip true) e.surface) (p : ℝ × ℝ) :
    (reflectEnd A hi hmark hmap).toFun p = A.toFun (stripReflect p) := rfl

namespace AffineEndRadiiCaps

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- The common domain of the caps of the input ends: the puncture is the polygon output `ζ₀`. -/
@[expose] def inputCapDomain (d : Domain n) : PolygonDomain 0 :=
  capDomain (d.angle 0) (d.angle_nonneg 0) (d.angle_lt 0)

theorem inputCapDomain_puncture (d : Domain n) (j : Fin 1) :
    (inputCapDomain d).puncture j = d.puncture 0 := rfl

private theorem strip_ne_puncture_zero (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    R.strip i p ≠ d.puncture 0 := by
  intro h
  have hz := centeredStrip_closed_ne_one (R.center i) (R.radius_pos i) hp
  have he := congrArg (outputFrame d).toFun h
  rw [outputFrame_output, R.strip_frame i hp] at he
  exact hz.2 he

theorem strip_mem_closedDisc (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    R.strip i p ∈ closedDisc :=
  (outputFrame d).mapsTo_closed_inv (centeredStrip_closed_ne_one (R.center i) (R.radius_pos i) hp).1

/-- **The end of the cap of end `i`**: `R.strip i` on `{s ≤ 0}`, an output end at `ζ₀`. -/
def inputCapEnd (i : Fin (n + 1)) : StripLikeEnd (inputCapDomain d) 0 :=
  (canonicalEndChart 0).transportMarked
    ((scaleGauge (R.center i) (R.radius i) (R.radius_pos i) 0).gauge.trans (outputFrame d).symm)
    (by
      change (outputFrame d).invFun ((scaleGauge (R.center i) (R.radius i) (R.radius_pos i)
        0).gauge.toFun (canonicalDomain.puncture 0)) = d.puncture 0
      rw [puncture_zero, BoundaryAffine.gauge_one, ← outputFrame_output d]
      exact (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0)))
    (by simp)
    (by
      intro p hp
      change (outputFrame d).invFun ((scaleGauge (R.center i) (R.radius i) (R.radius_pos i)
        0).gauge.toFun ((canonicalEndChart 0).toFun p)) ∈ (inputCapDomain d).surface
      rw [scaleGauge_strip (R.center i) (R.radius i) (R.radius_pos i) 0 hp.2]
      change R.strip i p ∈ (inputCapDomain d).surface
      rw [inputCapDomain, mem_capDomain_surface]
      exact ⟨strip_mem_closedDisc R i hp.2, strip_ne_puncture_zero R i hp.2⟩)

theorem inputCapEnd_apply (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (inputCapEnd R i).toFun p = R.strip i p := by
  unfold inputCapEnd
  rw [StripLikeEnd.transportMarked_apply]
  change (outputFrame d).invFun ((scaleGauge (R.center i) (R.radius i) (R.radius_pos i)
    0).gauge.toFun ((canonicalEndChart 0).toFun p)) = _
  rw [scaleGauge_strip (R.center i) (R.radius i) (R.radius_pos i) 0 hp]
  rfl

/-- The second puncture index `1 : Fin (n + 1)` of a domain with at least one input. -/
@[expose] def firstInput (hn : 1 ≤ n) : Fin (n + 1) := (⟨0, hn⟩ : Fin n).succ

/-- The cap domain of the output end: the puncture is the first input `ζ₁`. -/
@[expose] def outputCapDomain (d : Domain n) (hn : 1 ≤ n) : PolygonDomain 0 :=
  capDomain (d.angle (firstInput hn)) (d.angle_nonneg _) (d.angle_lt _)

theorem outputCapDomain_puncture (d : Domain n) (hn : 1 ≤ n) (j : Fin 1) :
    (outputCapDomain d hn).puncture j = d.puncture (firstInput hn) := rfl

/-- The auxiliary two-punctured domain `(ζ₀, ζ₁)`, carrying the extension of the output chart. -/
@[expose] def outputPairDomain (d : Domain n) (hn : 1 ≤ n) : PolygonDomain 1 where
  angle k := if k = 0 then d.angle 0 else d.angle (firstInput hn)
  angle_nonneg k := by split <;> exact d.angle_nonneg _
  angle_lt k := by split <;> exact d.angle_lt _
  ordered := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · simpa [firstInput] using d.ordered (Fin.succ_pos (⟨0, hn⟩ : Fin n))
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)

theorem outputPairDomain_puncture_zero (d : Domain n) (hn : 1 ≤ n) :
    (outputPairDomain d hn).puncture 0 = d.puncture 0 := by
  simp [outputPairDomain, PolygonDomain.puncture]

theorem outputPairDomain_puncture_one (d : Domain n) (hn : 1 ≤ n) :
    (outputPairDomain d hn).puncture 1 = d.puncture (firstInput hn) := by
  simp [outputPairDomain, PolygonDomain.puncture]

private theorem strip_zero_ne_firstInput {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    R.strip 0 p ≠ d.puncture (firstInput hn) := by
  intro h
  have hc := R.strip_coordinate 0 hp
  rw [h, firstInput, AffineEndRadii.framed_finite_mark (d := d) ⟨0, hn⟩] at hc
  change (finiteCoordinate d ⟨0, hn⟩ : ℂ) =
    (affineOutputAnchor d hn : ℂ) + (R.output : ℂ) * stripExp p.1 p.2 at hc
  have h0 : (R.output : ℂ) * stripExp p.1 p.2 = 0 := by
    rw [affineOutputAnchor] at hc
    linear_combination -hc
  exact mul_ne_zero (ofReal_ne_zero.mpr (R.radius_pos 0).ne') (stripExp_ne_zero _ _) h0

/-- The output chart `R.strip 0` on the input half strip `{s ≥ 0}`: an input end at `ζ₁` of the
two-punctured domain. -/
def outputExtension : StripLikeEnd (outputPairDomain d hn) 1 :=
  (canonicalEndChart 1).transportMarked
    ((scaleGauge (R.center 0) (R.radius 0) (R.radius_pos 0) 1).gauge.trans (outputFrame d).symm)
    (by
      change (outputFrame d).invFun ((scaleGauge (R.center 0) (R.radius 0) (R.radius_pos 0)
        1).gauge.toFun (canonicalDomain.puncture 1)) = (outputPairDomain d hn).puncture 1
      rw [scaleGauge_input, outputPairDomain_puncture_one]
      change (outputFrame d).invFun (realBoundaryPoint (finiteCoordinate d ⟨0, hn⟩)) =
        d.puncture (⟨0, hn⟩ : Fin n).succ
      rw [← outputFrame_input]
      exact (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary _)))
    (by simp)
    (by
      intro p hp
      change (outputFrame d).invFun ((scaleGauge (R.center 0) (R.radius 0) (R.radius_pos 0)
        1).gauge.toFun ((canonicalEndChart 1).toFun p)) ∈ (outputPairDomain d hn).surface
      rw [scaleGauge_strip (R.center 0) (R.radius 0) (R.radius_pos 0) 1 hp.2]
      change R.strip 0 p ∈ (outputPairDomain d hn).surface
      refine ⟨strip_mem_closedDisc R 0 hp.2, ?_⟩
      rintro ⟨k, hk⟩
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · rw [outputPairDomain_puncture_zero] at hk
        exact strip_ne_puncture_zero R 0 hp.2 hk.symm
      · have hk1 : (k.succ : Fin 2) = 1 := by fin_cases k; rfl
        rw [hk1, outputPairDomain_puncture_one] at hk
        exact strip_zero_ne_firstInput R hp.2 hk.symm)

theorem outputExtension_apply {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (outputExtension R).toFun p = R.strip 0 p := by
  unfold outputExtension
  rw [StripLikeEnd.transportMarked_apply]
  change (outputFrame d).invFun ((scaleGauge (R.center 0) (R.radius 0) (R.radius_pos 0)
    1).gauge.toFun ((canonicalEndChart 1).toFun p)) = _
  rw [scaleGauge_strip (R.center 0) (R.radius 0) (R.radius_pos 0) 1 hp]
  rfl

/-- **The end of the output cap**: `(s, t) ↦ R.strip 0 (-s, 1 - t)` on `{s ≤ 0}`, an output end at `ζ₁`. -/
def outputCapEnd : StripLikeEnd (outputCapDomain d hn) 0 :=
  reflectEnd (outputExtension R) one_ne_zero
    (by rw [outputCapDomain_puncture, outputPairDomain_puncture_one])
    (by
      intro p hp
      have hq := stripReflect_mem_endHalfStrip hp
      change (outputExtension R).toFun (stripReflect p) ∈ (outputCapDomain d hn).surface
      rw [outputExtension_apply R hq.2, outputCapDomain, mem_capDomain_surface]
      exact ⟨strip_mem_closedDisc R 0 hq.2, strip_zero_ne_firstInput R hq.2⟩)

theorem outputCapEnd_apply {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (outputCapEnd R).toFun p = R.strip 0 (-p.1, 1 - p.2) := by
  unfold outputCapEnd
  rw [reflectEnd_apply, outputExtension_apply R (stripReflect_mem_closedStrip hp)]
  rfl

end AffineEndRadiiCaps

end JainFirst.Unconditional.Polygon.Caps
