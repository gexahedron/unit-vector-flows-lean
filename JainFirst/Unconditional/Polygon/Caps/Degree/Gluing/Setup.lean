module

public import JainFirst.Unconditional.Polygon.Caps.OutputCapPlanes
public import JainFirst.Unconditional.Polygon.Caps.CapInstanceFredholm
public import JainFirst.Floer.V4.PolygonCharts.AffineEndPartition
public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapEnds
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineDomainTransportCoordinates

/-!
# The host coordinates of the gluing theorem GZ (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, linear gluing (11.9), for a strip body `Z`
capped by the cap of the first input end at `s → +∞` and by the output cap at `s → −∞` (the configuration of
the proofs of Lemmas 11.9 and 11.11). All three pieces live in the closed disc of one polygon domain `d`
with end radii `R : AffineEndRadii d hn`; in the coordinates `(s, t)` of the first input end chart
`R.strip i₁` (`i₁ = firstInput hn`) the disc minus `{ζ₀, ζ₁}` is the closed strip, `ζ₁` at `s = +∞`,
`ζ₀` at `s = −∞`. The other punctures of `d` are ordinary boundary points in this picture.

* `gzShift R = log (R.output / R.input ⟨0, hn⟩) / π > 0` and `strip_zero_eq`:
  `R.strip 0 p = R.strip i₁ (p.1 − gzShift R, p.2)` (the output chart is a translate of the chart of `i₁`);
* the coordinate `Γ₁ = R.chartCoordinate i₁` on `(outputPairDomain d hn).surface = D̄ \ {ζ₀, ζ₁}`:
  `contDiffAt_gzCoord`, `gzCoord_mem_closedStrip`, `strip_gzCoord`, `gzCoord_strip`, the boundary sides
  `gzCoord_circle`, and the depths `endDepth_firstInput_eq` (`= s`), `endDepth_zero_eq` (`= −s − τ`).
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.CayleyEnds JainFirst.Floer.UnaryStrip JainFirst.NativeInterface
  JainFirst.NativeInterface.V2 JainFirst.NativeInterface.V2.MarkedAffineSplice
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
open JainFirst.NativeInterface.PolygonEndLocalization JainFirst.Unconditional.Polygon.Caps.Excision
open AffineEndRadiiCaps

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-! ### The shift between the output chart and the chart of the first input -/

/-- **The shift** `τ = log (R.output / R.input ⟨0, hn⟩) / π`. -/
@[expose] def gzShift : ℝ := Real.log (R.output / R.input ⟨0, hn⟩) / Real.pi

theorem radius_firstInput : R.radius (firstInput hn) = R.input ⟨0, hn⟩ := by rfl

theorem center_firstInput : R.center (firstInput hn) = finiteCoordinate d ⟨0, hn⟩ := by rfl

theorem center_zero_eq_firstInput : R.center 0 = R.center (firstInput hn) := by rfl

theorem radius_zero_eq : R.radius 0 = R.output := by rfl

theorem firstInput_ne_zero : firstInput hn ≠ 0 := Fin.succ_ne_zero _

theorem two_input_lt_output : 2 * R.input ⟨0, hn⟩ < R.output := by
  have h := R.output_wide ⟨0, hn⟩
  have h0 : ‖(finiteCoordinate d ⟨0, hn⟩ : ℂ) - (affineOutputAnchor d hn : ℂ)‖ = 0 := by
    simp [affineOutputAnchor]
  linarith

theorem gzShift_pos : 0 < gzShift R := by
  unfold gzShift
  refine div_pos (Real.log_pos ?_) Real.pi_pos
  rw [one_lt_div (R.input_pos _)]
  linarith [two_input_lt_output R, R.input_pos ⟨0, hn⟩]

theorem exp_pi_mul_gzShift : Real.exp (Real.pi * gzShift R) = R.output / R.input ⟨0, hn⟩ := by
  unfold gzShift
  rw [mul_div_cancel₀ _ Real.pi_ne_zero, Real.exp_log]
  exact div_pos (R.radius_pos 0) (R.input_pos _)

/-- **The output chart is a translate of the chart of the first input.** -/
theorem strip_zero_eq (p : ℝ × ℝ) :
    R.strip 0 p = R.strip (firstInput hn) (p.1 - gzShift R, p.2) := by
  have hr : (R.radius 0 : ℂ) * stripExp p.1 p.2 =
      (R.radius (firstInput hn) : ℂ) * stripExp (p.1 - gzShift R) p.2 := by
    rw [sub_eq_add_neg, stripExp_length_translate, ← mul_assoc, ← ofReal_mul,
      show -Real.pi * -gzShift R = Real.pi * gzShift R by ring, exp_pi_mul_gzShift,
      radius_firstInput, radius_zero_eq,
      mul_div_cancel₀ _ (R.input_pos ⟨0, hn⟩).ne']
  change (outputFrame d).invFun (centeredStrip (R.center 0) (R.radius 0) p) =
    (outputFrame d).invFun (centeredStrip (R.center (firstInput hn)) (R.radius (firstInput hn))
      (p.1 - gzShift R, p.2))
  unfold centeredStrip
  simp only []
  rw [hr]
  rfl

/-! ### The two-punctured surface `D̄ \ {ζ₀, ζ₁}` -/

/-- The surface `D̄ \ {ζ₀, ζ₁}` of the two-punctured domain `(ζ₀, ζ₁)`. -/
abbrev gzSurface (d : Domain n) (hn : 1 ≤ n) : Set ℂ := (outputPairDomain d hn).surface

local notation "Spair" => gzSurface d hn

theorem mem_pairSurface_iff {z : ℂ} :
    z ∈ Spair ↔ z ∈ closedDisc ∧ z ≠ d.puncture 0 ∧ z ≠ d.puncture (firstInput hn) := by
  constructor
  · rintro ⟨hz, h⟩
    refine ⟨hz, fun e ↦ h ⟨0, ?_⟩, fun e ↦ h ⟨1, ?_⟩⟩
    · rw [outputPairDomain_puncture_zero, e]
    · rw [outputPairDomain_puncture_one, e]
  · rintro ⟨hz, h0, h1⟩
    refine ⟨hz, ?_⟩
    rintro ⟨k, hk⟩
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
    · exact h0 (by rw [← hk, outputPairDomain_puncture_zero])
    · have hk1 : (k.succ : Fin 2) = 1 := by fin_cases k; rfl
      rw [hk1, outputPairDomain_puncture_one] at hk
      exact h1 hk.symm

theorem pairSurface_subset_inputCap : Spair ⊆ (inputCapDomain d).surface := by
  intro z hz
  obtain ⟨hz, h0, -⟩ := (mem_pairSurface_iff (hn := hn)).1 hz
  rw [inputCapDomain, mem_capDomain_surface]
  exact ⟨hz, h0⟩

theorem pairSurface_subset_outputCap : Spair ⊆ (outputCapDomain d hn).surface := by
  intro z hz
  obtain ⟨hz, -, h1⟩ := (mem_pairSurface_iff (hn := hn)).1 hz
  rw [outputCapDomain, mem_capDomain_surface]
  exact ⟨hz, h1⟩

theorem openDisc_subset_pairSurface : Floer.openDisc ⊆ Spair :=
  DiscBoundaryExpansion.openDisc_subset_surface _

/-- The half-plane coordinate of the first input is the centre of its chart. -/
theorem halfPlane_firstInput :
    outputHalfPlaneCoordinate d (d.puncture (firstInput hn)) = (R.center (firstInput hn) : ℂ) := by
  rw [center_firstInput]
  exact AffineEndRadii.framed_finite_mark (d := d) ⟨0, hn⟩

/-! ### The coordinate `Γ₁` of the first input -/

/-- The input cap displacement of the first input end, at the first input puncture, vanishes. -/
theorem displacement_firstInput :
    (inputCapDisplacement R (firstInput hn)).toFun (d.puncture (firstInput hn)) = 0 := by
  change (outputHalfPlaneCoordinate (inputCapDomain d) (d.puncture (firstInput hn)) -
    (R.center (firstInput hn) : ℂ)) / (R.radius (firstInput hn) : ℂ) = 0
  rw [outputHalfPlaneCoordinate_inputCapDomain, halfPlane_firstInput, sub_self, zero_div]

theorem displacement_ne_zero {z : ℂ} (hz : z ∈ Spair) :
    (inputCapDisplacement R (firstInput hn)).toFun z ≠ 0 := by
  intro h
  have hz1 := ((mem_pairSurface_iff (hn := hn)).1 hz).2.2
  have hp : d.puncture (firstInput hn) ∈ (inputCapDomain d).surface := by
    rw [inputCapDomain, mem_capDomain_surface]
    refine ⟨sphere_subset_closedBall (d.puncture_mem_discBoundary _), fun e ↦ ?_⟩
    exact Fin.succ_ne_zero _ (Floer.V4.polygonDomain_puncture_injective _
      (e.trans (inputCapDomain_puncture d 0)))
  exact hz1 ((inputCapDisplacement R (firstInput hn)).injOn (pairSurface_subset_inputCap hz) hp
    (h.trans (displacement_firstInput R).symm))

theorem chartCoordinate_firstInput_eq (z : ℂ) :
    R.chartCoordinate (firstInput hn) z =
      Complex.equivRealProdCLM (stripLog ((inputCapDisplacement R (firstInput hn)).toFun z)) := by
  change Complex.equivRealProdCLM (stripLog ((outputHalfPlaneCoordinate d z -
    (R.center (firstInput hn) : ℂ)) / (R.radius (firstInput hn) : ℂ))) =
    Complex.equivRealProdCLM (stripLog ((outputHalfPlaneCoordinate (inputCapDomain d) z -
      (R.center (firstInput hn) : ℂ)) / (R.radius (firstInput hn) : ℂ)))
  rw [outputHalfPlaneCoordinate_inputCapDomain]

/-- **`Γ₁` is smooth on `D̄ \ {ζ₀, ζ₁}`** (through the other punctures). -/
theorem contDiffAt_gzCoord {z : ℂ} (hz : z ∈ Spair) :
    ContDiffAt ℝ ∞ (R.chartCoordinate (firstInput hn)) z := by
  have hsurf := pairSurface_subset_inputCap hz
  have h := contDiffAt_stripLog_comp ((inputCapDisplacement R (firstInput hn)).smooth z hsurf)
    ((inputCapDisplacement R (firstInput hn)).im_nonneg z hsurf) (displacement_ne_zero R hz)
  have he : R.chartCoordinate (firstInput hn) =
      fun w ↦ Complex.equivRealProdCLM (stripLog ((inputCapDisplacement R (firstInput hn)).toFun w)) :=
    funext (chartCoordinate_firstInput_eq R)
  rw [he]
  exact h

theorem gzCoord_mem_closedStrip {z : ℂ} (hz : z ∈ Spair) :
    R.chartCoordinate (firstInput hn) z ∈ closedStrip := by
  rw [chartCoordinate_firstInput_eq]
  exact stripLog_im_mem ((inputCapDisplacement R (firstInput hn)).im_nonneg z
    (pairSurface_subset_inputCap hz))

/-- **`R.strip i₁` inverts `Γ₁`** on `D̄ \ {ζ₀, ζ₁}`. -/
theorem strip_gzCoord {z : ℂ} (hz : z ∈ Spair) :
    R.strip (firstInput hn) (R.chartCoordinate (firstInput hn) z) = z := by
  have hsurf := pairSurface_subset_inputCap hz
  set a := (inputCapDisplacement R (firstInput hn)).toFun z with ha_def
  have ha : a ≠ 0 := displacement_ne_zero R hz
  have hq : R.chartCoordinate (firstInput hn) z = Complex.equivRealProdCLM (stripLog a) :=
    chartCoordinate_firstInput_eq R z
  have hr : (R.radius (firstInput hn) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (R.radius_pos _).ne'
  have hW : (R.center (firstInput hn) : ℂ) + (R.radius (firstInput hn) : ℂ) * a =
      outputHalfPlaneCoordinate (inputCapDomain d) z := by
    rw [ha_def]
    change (R.center (firstInput hn) : ℂ) + (R.radius (firstInput hn) : ℂ) *
      ((outputHalfPlaneCoordinate (inputCapDomain d) z - (R.center (firstInput hn) : ℂ)) /
        (R.radius (firstInput hn) : ℂ)) = _
    field_simp
    ring
  have hexp : stripExp (R.chartCoordinate (firstInput hn) z).1
      (R.chartCoordinate (firstInput hn) z).2 = a := by
    rw [hq]
    simpa using stripExp_stripLog ha
  have h1 : R.strip (firstInput hn) (R.chartCoordinate (firstInput hn) z) =
      fromOutputHalfPlane (inputCapDomain d) ((R.center (firstInput hn) : ℂ) +
        (R.radius (firstInput hn) : ℂ) * stripExp (R.chartCoordinate (firstInput hn) z).1
          (R.chartCoordinate (firstInput hn) z).2) := rfl
  rw [h1, hexp, hW]
  exact fromOutputHalfPlane_left _ hsurf

/-- `Γ₁` inverts `R.strip i₁` on the closed strip. -/
theorem gzCoord_strip {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
    R.chartCoordinate (firstInput hn) (R.strip (firstInput hn) q) = q := by
  rw [← R.chart_apply (firstInput hn) hq]
  exact R.chartCoordinate_chart (firstInput hn) hq

theorem strip_mem_pairSurface {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
    R.strip (firstInput hn) q ∈ Spair := by
  rw [mem_pairSurface_iff]
  refine ⟨strip_mem_closedDisc R _ hq, fun e ↦ ?_, fun e ↦ ?_⟩
  · have hz := centeredStrip_closed_ne_one (R.center (firstInput hn)) (R.radius_pos (firstInput hn)) hq
    have he := congrArg (outputFrame d).toFun e
    rw [outputFrame_output] at he
    have hfr : (outputFrame d).toFun (R.strip (firstInput hn) q) =
        centeredStrip (R.center (firstInput hn)) (R.radius (firstInput hn)) q :=
      (outputFrame d).inverse.2 hz.1
    exact hz.2 (hfr.symm.trans he)
  · have hc := R.strip_coordinate (firstInput hn) hq
    rw [e, halfPlane_firstInput] at hc
    have h0 : (R.radius (firstInput hn) : ℂ) * stripExp q.1 q.2 = 0 := by linear_combination -hc
    exact mul_ne_zero (ofReal_ne_zero.mpr (R.radius_pos _).ne') (stripExp_ne_zero' _ _) h0

/-- On the boundary circle the coordinate `Γ₁` lies on a side of the strip. -/
theorem gzCoord_circle {z : ℂ} (hz : z ∈ Spair) (hb : ‖z‖ = 1) :
    (R.chartCoordinate (firstInput hn) z).2 = 0 ∨ (R.chartCoordinate (firstInput hn) z).2 = 1 := by
  have hq := gzCoord_mem_closedStrip R hz
  have hback := strip_gzCoord R hz
  by_contra h
  simp only [not_or] at h
  set q := R.chartCoordinate (firstInput hn) z with hq_def
  have hp : ((-1 : ℝ), q.2) ∈ endInterior (0 : Fin (0 + 1)) :=
    mem_endInterior_iff.2 ⟨by simp, lt_of_le_of_ne hq.1 (Ne.symm h.1), lt_of_le_of_ne hq.2 h.2⟩
  have h1 := (shiftedInputCapEnd R (firstInput hn) (q.1 + 1)).mapsTo_interior _ hp
  rw [shiftedInputCapEnd_apply R _ _ (interior_subset hp).2] at h1
  have he : ((-1 : ℝ) + (q.1 + 1), q.2) = q := by ext <;> simp
  rw [he, hback] at h1
  exact absurd (mem_ball_zero_iff.1 h1) (by rw [hb]; exact lt_irrefl 1)

/-- The side of a circle point in the coordinates `Γ₁`. -/
@[expose] def gzSide (z : ℂ) : Bool := decide ((R.chartCoordinate (firstInput hn) z).2 = 1)

theorem gzCoord_eq_side {z : ℂ} (hz : z ∈ Spair) (hb : ‖z‖ = 1) :
    R.chartCoordinate (firstInput hn) z =
      ((R.chartCoordinate (firstInput hn) z).1, if gzSide R z then 1 else 0) := by
  ext
  · rfl
  · rcases gzCoord_circle R hz hb with h | h
    · have hs : gzSide R z = false := by simp [gzSide, h]
      rw [hs, h]
      rfl
    · have hs : gzSide R z = true := by simp [gzSide, h]
      rw [hs, h]
      rfl

/-- A circle point of `D̄ \ {ζ₀, ζ₁}` is the chart point of its coordinate and side. -/
theorem strip_gzCoord_side {z : ℂ} (hz : z ∈ Spair) (hb : ‖z‖ = 1) :
    R.strip (firstInput hn) ((R.chartCoordinate (firstInput hn) z).1, if gzSide R z then 1 else 0) =
      z := by
  rw [← gzCoord_eq_side R hz hb]
  exact strip_gzCoord R hz

/-! ### The depths of the two ends -/

theorem endDepth_firstInput_eq (z : ℂ) :
    R.endDepth (firstInput hn) z = (R.chartCoordinate (firstInput hn) z).1 := by
  unfold AffineEndRadii.endDepth
  split_ifs with h
  · exact absurd h firstInput_ne_zero
  · rfl

theorem stripLog_ofReal_mul {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : u ≠ 0) :
    stripLog ((r : ℂ) * u) = stripLog u - ((Real.log r / Real.pi : ℝ) : ℂ) := by
  unfold stripLog
  have hu' : -Complex.I * u ≠ 0 := mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hu
  rw [show -Complex.I * ((r : ℂ) * u) = (r : ℂ) * (-Complex.I * u) by ring,
    Complex.log_ofReal_mul hr hu']
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- **The output coordinate is the translate of `Γ₁`** on `D̄ \ {ζ₀, ζ₁}`. -/
theorem chartCoordinate_zero_eq {z : ℂ} (hz : z ∈ Spair) :
    R.chartCoordinate 0 z = ((R.chartCoordinate (firstInput hn) z).1 + gzShift R,
      (R.chartCoordinate (firstInput hn) z).2) := by
  have ha := displacement_ne_zero R hz
  set W := outputHalfPlaneCoordinate d z
  have hr0 : (R.radius 0 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (R.radius_pos 0).ne'
  have hr1 : (R.radius (firstInput hn) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (R.radius_pos _).ne'
  have hu₁ : (W - (R.center (firstInput hn) : ℂ)) / (R.radius (firstInput hn) : ℂ) ≠ 0 := by
    have h := ha
    change (outputHalfPlaneCoordinate (inputCapDomain d) z - (R.center (firstInput hn) : ℂ)) /
      (R.radius (firstInput hn) : ℂ) ≠ 0 at h
    rwa [outputHalfPlaneCoordinate_inputCapDomain] at h
  have hu₀ : (W - (R.center 0 : ℂ)) / (R.radius 0 : ℂ) ≠ 0 := by
    rw [center_zero_eq_firstInput]
    intro h0
    apply hu₁
    rw [div_eq_zero_iff] at h0 ⊢
    exact h0.elim Or.inl (fun h ↦ absurd h hr0)
  have hrel : (W - (R.center (firstInput hn) : ℂ)) / (R.radius (firstInput hn) : ℂ) =
      ((R.output / R.input ⟨0, hn⟩ : ℝ) : ℂ) * ((W - (R.center 0 : ℂ)) / (R.radius 0 : ℂ)) := by
    rw [center_zero_eq_firstInput, radius_zero_eq, radius_firstInput]
    have hi : (R.input ⟨0, hn⟩ : ℂ) ≠ 0 := ofReal_ne_zero.mpr (R.input_pos _).ne'
    have ho : (R.output : ℂ) ≠ 0 := by
      rw [← radius_zero_eq R]; exact hr0
    push_cast
    field_simp
  have h1 : R.chartCoordinate (firstInput hn) z =
      Complex.equivRealProdCLM (stripLog ((W - (R.center 0 : ℂ)) / (R.radius 0 : ℂ)) -
        ((Real.log (R.output / R.input ⟨0, hn⟩) / Real.pi : ℝ) : ℂ)) := by
    change Complex.equivRealProdCLM (stripLog ((W - (R.center (firstInput hn) : ℂ)) /
      (R.radius (firstInput hn) : ℂ))) = _
    have ho : 0 < R.output := by rw [← radius_zero_eq R]; exact R.radius_pos 0
    rw [hrel, stripLog_ofReal_mul (div_pos ho (R.input_pos ⟨0, hn⟩)) hu₀]
  have h0 : R.chartCoordinate 0 z =
      Complex.equivRealProdCLM (stripLog ((W - (R.center 0 : ℂ)) / (R.radius 0 : ℂ))) := rfl
  rw [h0, h1]
  ext <;> simp [gzShift]

/-- **The output depth in the coordinates of the first input**: `dep₀ = −s − τ`. -/
theorem endDepth_zero_eq {z : ℂ} (hz : z ∈ Spair) :
    R.endDepth 0 z = -(R.chartCoordinate (firstInput hn) z).1 - gzShift R := by
  unfold AffineEndRadii.endDepth
  rw [ite_eq_left rfl, chartCoordinate_zero_eq R hz]
  ring

/-! ### The cap planes on the circle in the coordinates `Γ₁` -/

section Caps

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λs Λe : Submodule ℝ V}

theorem puncture_zero_ne_firstInput : d.puncture 0 ≠ d.puncture (firstInput hn) := fun h ↦
  firstInput_ne_zero (hn := hn) (Floer.V4.polygonDomain_puncture_injective _ h).symm

/-- The input cap planes at a circle point with `s ≤ L` are the end planes of the path. -/
theorem inputCapPlanes_circle (γ : CapPath Ω J Λs Λe) {L : ℝ} {z : ℂ} (hz : z ∈ Spair) (hb : ‖z‖ = 1)
    (hs : (R.chartCoordinate (firstInput hn) z).1 ≤ L) :
    inputCapPlanes R γ (firstInput hn) L 0 z = if gzSide R z then Λe else Λs := by
  conv_lhs => rw [← strip_gzCoord_side R hz hb]
  exact inputCapPlanes_strip R γ (firstInput hn) hs (gzSide R z) 0

/-- The output cap planes at a circle point with output depth `≤ L'` are the end planes of the path, the sides
exchanged (start plane on the side `t = 1`). -/
theorem outputCapPlanes_circle (γ : CapPath Ω J Λs Λe) {L' : ℝ} {z : ℂ} (hz : z ∈ Spair) (hb : ‖z‖ = 1)
    (hs : R.endDepth 0 z ≤ L') :
    outputCapPlanes R γ L' 0 z = if gzSide R z then Λs else Λe := by
  have hpt : R.strip 0 (-(R.endDepth 0 z), 1 - (if !gzSide R z then 1 else 0)) = z := by
    rw [strip_zero_eq, endDepth_zero_eq R hz]
    have he : ((-(-(R.chartCoordinate (firstInput hn) z).1 - gzShift R) - gzShift R,
        1 - (if !gzSide R z then (1 : ℝ) else 0)) : ℝ × ℝ) =
        ((R.chartCoordinate (firstInput hn) z).1, if gzSide R z then 1 else 0) := by
      cases gzSide R z <;> ext <;> simp
    simp only [] at he ⊢
    rw [he]
    exact strip_gzCoord_side R hz hb
  conv_lhs => rw [← hpt]
  rw [outputCapPlanes_strip R γ hs (!gzSide R z) 0]
  cases gzSide R z <;> rfl

end Caps

end JainFirst.Unconditional.Polygon.Caps.Degree
