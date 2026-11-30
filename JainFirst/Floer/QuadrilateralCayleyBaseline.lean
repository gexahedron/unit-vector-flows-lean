module

public import JainFirst.Floer.CenteredCayleyEndCharts
public import JainFirst.NativeInterface.V2.OneNodeRawInheritedEnds
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeWideCollars
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.Floer.Cards.ClassInvariant3Germ

/-!
# Centered end charts on every normalized quadrilateral

A smooth small radius is bounded by each of the two variable adjacent
gaps. Each finite input is centered at its own real Cayley mark, and the
output is the exterior of a fixed large circle centered at the first input.
-/

public noncomputable section

open Complex Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2

open Floer Floer.CayleyEnds

/-- The Cayley distance from the first input to the middle input. -/
def quadrilateralCayleyStep (d : NormalizedDomain 3) : ℝ :=
  boundaryCayleyCoordinate (d.val.angle 2) - a

theorem quadrilateralCayleyStep_pos (d : NormalizedDomain 3) : 0 < quadrilateralCayleyStep d := by
  have h : α < d.val.angle 2 := by
    exact (d.property.2.2 (1 : Fin 4) rfl).symm.trans_lt
      (d.val.ordered (by decide : (1 : Fin 4) < 2))
  exact sub_pos.mpr (strictMonoOn_boundaryCayleyCoordinate α_mem (normalized_angle_two_mem d) h)

theorem quadrilateralCayleyStep_lt_gap (d : NormalizedDomain 3) :
    quadrilateralCayleyStep d < oneNodeCayleyGap := by
  have h : d.val.angle 2 < β := by
    exact (d.val.ordered (by decide : (2 : Fin 4) < Fin.last 3)).trans_le d.property.2.1.le
  change boundaryCayleyCoordinate (d.val.angle 2) - a < b - a
  exact sub_lt_sub_right (strictMonoOn_boundaryCayleyCoordinate (normalized_angle_two_mem d) β_mem h) _

/-- Each finite end is centered at its mark and the output uses the first-input anchor. -/
def quadrilateralCayleyCenter (d : NormalizedDomain 3) (i : Fin 4) : ℝ :=
  ![a, a, a + quadrilateralCayleyStep d, b] i

/-- A single smooth small radius for the three finite input charts. -/
def quadrilateralInputRadius (d : NormalizedDomain 3) (ε : ℝ) : ℝ :=
  ε * (quadrilateralCayleyStep d * (oneNodeCayleyGap - quadrilateralCayleyStep d)) / (16 * oneNodeCayleyGap)

/-- The lower Cayley modulus of the whole output chart. -/
def quadrilateralOutputRadius (ε : ℝ) : ℝ :=
  4 * oneNodeCayleyGap + ε⁻¹

def quadrilateralCayleyRadius (d : NormalizedDomain 3) (ε : ℝ) (i : Fin 4) : ℝ :=
  if i = 0 then quadrilateralOutputRadius ε else quadrilateralInputRadius d ε

theorem quadrilateralInputRadius_pos (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) :
    0 < quadrilateralInputRadius d ε := by
  unfold quadrilateralInputRadius
  exact div_pos (mul_pos hε (mul_pos (quadrilateralCayleyStep_pos d)
    (sub_pos.mpr (quadrilateralCayleyStep_lt_gap d)))) (mul_pos (by norm_num) oneNodeCayleyGap_pos)

theorem quadrilateralOutputRadius_gt (ε : ℝ) (hε : 0 < ε) :
    4 * oneNodeCayleyGap < quadrilateralOutputRadius ε :=
  lt_add_of_pos_right _ (inv_pos.mpr hε)

private theorem inputRadius_bounds (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    16 * quadrilateralInputRadius d ε ≤ quadrilateralCayleyStep d ∧
      16 * quadrilateralInputRadius d ε ≤ oneNodeCayleyGap - quadrilateralCayleyStep d := by
  let w := quadrilateralCayleyStep d
  let Δ := oneNodeCayleyGap
  have hw : 0 < w := quadrilateralCayleyStep_pos d
  have hwΔ : w < Δ := quadrilateralCayleyStep_lt_gap d
  have hΔ : 0 < Δ := oneNodeCayleyGap_pos
  have hwprod : 0 ≤ w * (Δ - w) := mul_nonneg hw.le (sub_nonneg.mpr hwΔ.le)
  have hεw := mul_le_mul_of_nonneg_right hε₁ hwprod
  have hformula : 16 * quadrilateralInputRadius d ε = ε * (w * (Δ - w)) / Δ := by
    unfold quadrilateralInputRadius
    change 16 * (ε * (w * (Δ - w)) / (16 * Δ)) = _
    field_simp [hΔ.ne']
  rw [hformula]
  constructor
  · apply (div_le_iff₀ hΔ).2
    exact (by simpa only [one_mul] using hεw : ε * (w * (Δ - w)) ≤ w * (Δ - w)).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ hw.le) hw.le)
  · apply (div_le_iff₀ hΔ).2
    have h := mul_le_mul_of_nonneg_right hwΔ.le (sub_nonneg.mpr hwΔ.le)
    rw [mul_comm Δ] at h
    exact (by simpa only [one_mul] using hεw : ε * (w * (Δ - w)) ≤ w * (Δ - w)).trans h

private theorem anchor_bounds (d : NormalizedDomain 3) (i : Fin 4) :
    a ≤ quadrilateralCayleyCenter d i ∧ quadrilateralCayleyCenter d i ≤ b := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨le_rfl, a_lt_b.le⟩
  · exact ⟨le_rfl, a_lt_b.le⟩
  · change a ≤ a + quadrilateralCayleyStep d ∧ a + quadrilateralCayleyStep d ≤ b
    have h₂ := quadrilateralCayleyStep_lt_gap d
    change quadrilateralCayleyStep d < b - a at h₂
    exact ⟨by linarith [quadrilateralCayleyStep_pos d], by linarith⟩
  · exact ⟨a_lt_b.le, le_rfl⟩

private theorem fromAnchor_norm_le_gap (d : NormalizedDomain 3) (i : Fin 4) :
    ‖(quadrilateralCayleyCenter d i : ℂ) - (a : ℂ)‖ ≤ oneNodeCayleyGap := by
  obtain ⟨h₀, h₁⟩ := anchor_bounds d i
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h₀)]
  change quadrilateralCayleyCenter d i - a ≤ b - a
  linarith

private theorem finiteCenter_gap (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
    16 * quadrilateralInputRadius d ε ≤ ‖(quadrilateralCayleyCenter d i : ℂ) - (quadrilateralCayleyCenter d j : ℂ)‖ := by
  obtain ⟨h₁, h₂⟩ := inputRadius_bounds d hε hε₁
  have hm (i j : Fin 4) (hi : i ≠ 0) (hlt : i < j) :
      16 * quadrilateralInputRadius d ε ≤ quadrilateralCayleyCenter d j - quadrilateralCayleyCenter d i := by
    fin_cases i <;> fin_cases j <;> norm_num at hi <;> norm_num at hlt
    · change 16 * quadrilateralInputRadius d ε ≤ a + quadrilateralCayleyStep d - a
      linarith
    · change 16 * quadrilateralInputRadius d ε ≤ b - a
      have h := quadrilateralCayleyStep_lt_gap d
      change quadrilateralCayleyStep d < b - a at h
      linarith
    · change 16 * quadrilateralInputRadius d ε ≤ b - (a + quadrilateralCayleyStep d)
      change 16 * quadrilateralInputRadius d ε ≤ (b - a) - quadrilateralCayleyStep d at h₂
      linarith
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hb := hm i j hi hlt
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith [quadrilateralInputRadius_pos d hε])]
    linarith
  · have hb := hm j i hj hgt
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [quadrilateralInputRadius_pos d hε])]
    linarith

private theorem normalizedOutput_one (d : NormalizedDomain 3) : d.val.puncture 0 = 1 := by
  simp [PolygonDomain.puncture, d.property.1]

private theorem finitePuncture_cayley (d : NormalizedDomain 3) {i : Fin 4} (hi : i ≠ 0) :
    d.val.puncture i = cayley (quadrilateralCayleyCenter d i : ℂ) := by
  have ht : 0 < d.val.angle i := by
    have h := d.val.ordered (Fin.pos_iff_ne_zero.mpr hi)
    rwa [d.property.1] at h
  have hc : boundaryCayleyCoordinate (d.val.angle i) = quadrilateralCayleyCenter d i := by
    have hi' : i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp_all
    rcases hi' with rfl | rfl | rfl
    · rw [d.property.2.2 (1 : Fin 4) rfl]
      rfl
    · change boundaryCayleyCoordinate (d.val.angle 2) = a + quadrilateralCayleyStep d
      unfold quadrilateralCayleyStep
      ring
    · change boundaryCayleyCoordinate (d.val.angle (Fin.last 3)) = b
      rw [d.property.2.1]
      rfl
  exact (phase_eq_cayley ⟨ht, d.val.angle_lt i⟩).trans (congrArg (fun t : ℝ ↦ cayley (t : ℂ)) hc)


private theorem cayleyRadius_pos (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) (i : Fin 4) :
    0 < quadrilateralCayleyRadius d ε i := by
  unfold quadrilateralCayleyRadius
  split
  · exact (mul_pos (by norm_num) oneNodeCayleyGap_pos).trans (quadrilateralOutputRadius_gt ε hε)
  · exact quadrilateralInputRadius_pos d hε

private theorem mapDisplacement_norm (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) :
    ‖halfPlaneCoordinate (centeredStrip c ρ p) - (c : ℂ)‖ = ρ * Real.exp (-Real.pi * p.1) := by
  rw [halfPlaneCoordinate_centeredStrip c hρ hp, add_sub_cancel_left, norm_mul, norm_real,
    Real.norm_eq_abs, abs_of_pos hρ, norm_stripExp]

private theorem inputRadius_le_gap (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    16 * quadrilateralInputRadius d ε ≤ oneNodeCayleyGap :=
  (inputRadius_bounds d hε hε₁).1.trans (quadrilateralCayleyStep_lt_gap d).le

private theorem outputDisplacement (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε)
    (i : Fin 4) (hi : i = 0) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    quadrilateralOutputRadius ε ≤
      ‖halfPlaneCoordinate (centeredStrip (quadrilateralCayleyCenter d i) (quadrilateralCayleyRadius d ε i) p) -
        (a : ℂ)‖ := by
  subst i
  have hs : p.1 ≤ 0 := hp.1
  have he : 1 ≤ Real.exp (-Real.pi * p.1) :=
    Real.one_le_exp_iff.2 (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr Real.pi_pos.le) hs)
  change quadrilateralOutputRadius ε ≤ ‖halfPlaneCoordinate (centeredStrip a (quadrilateralOutputRadius ε) p) - (a : ℂ)‖
  have hR : 0 < quadrilateralOutputRadius ε := cayleyRadius_pos d hε 0
  rw [mapDisplacement_norm a hR hp.2]
  exact (mul_one (quadrilateralOutputRadius ε)).symm.trans_le
    (mul_le_mul_of_nonneg_left he (cayleyRadius_pos d hε 0).le)

private theorem inputDisplacement (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε)
    (i : Fin 4) (hi : i ≠ 0) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    ‖halfPlaneCoordinate (centeredStrip (quadrilateralCayleyCenter d i) (quadrilateralCayleyRadius d ε i) p) -
        (quadrilateralCayleyCenter d i : ℂ)‖ ≤ quadrilateralInputRadius d ε := by
  have hs : 0 ≤ p.1 := by simpa [hi] using hp.1
  have he : Real.exp (-Real.pi * p.1) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) hs)
  rw [mapDisplacement_norm _ (cayleyRadius_pos d hε i) hp.2, quadrilateralCayleyRadius, ite_eq_right hi]
  exact (mul_le_mul_of_nonneg_left he (quadrilateralInputRadius_pos d hε).le).trans_eq (mul_one _)

private theorem centeredStrip_mapsTo (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (i : Fin 4) :
    MapsTo (centeredStrip (quadrilateralCayleyCenter d i) (quadrilateralCayleyRadius d ε i))
      (endHalfStrip (decide (i = 0))) d.val.surface := by
  intro p hp
  let c := quadrilateralCayleyCenter d i
  let ρ := quadrilateralCayleyRadius d ε i
  let z := centeredStrip c ρ p
  have hz := centeredStrip_closed_ne_one c (cayleyRadius_pos d hε i) hp.2
  refine ⟨hz.1, ?_⟩
  rintro ⟨j, hj⟩
  change d.val.puncture j = z at hj
  have hj0 : j ≠ 0 := by
    intro h
    subst j
    rw [normalizedOutput_one] at hj
    exact hz.2 hj.symm
  have hx : halfPlaneCoordinate z = (quadrilateralCayleyCenter d j : ℂ) := by
    rw [← hj, finitePuncture_cayley d hj0]
    exact inverseCayley_cayley (z := (quadrilateralCayleyCenter d j : ℂ))
      (by rw [ofReal_im])
  by_cases hi : i = 0
  · have hO := outputDisplacement d hε i hi hp
    change quadrilateralOutputRadius ε ≤ ‖halfPlaneCoordinate z - (a : ℂ)‖ at hO
    rw [hx] at hO
    linarith [fromAnchor_norm_le_gap d j, quadrilateralOutputRadius_gt ε hε, oneNodeCayleyGap_pos]
  · have hI := inputDisplacement d hε i hi hp
    change ‖halfPlaneCoordinate z - (c : ℂ)‖ ≤ quadrilateralInputRadius d ε at hI
    rw [hx] at hI
    by_cases hij : j = i
    · subst j
      have he := halfPlaneCoordinate_centeredStrip c (cayleyRadius_pos d hε i) hp.2
      change halfPlaneCoordinate z = (c : ℂ) + (ρ : ℂ) * stripExp p.1 p.2 at he
      rw [he] at hx
      have hzero : (ρ : ℂ) * stripExp p.1 p.2 = 0 := by linear_combination hx
      exact mul_ne_zero (ofReal_ne_zero.mpr (cayleyRadius_pos d hε i).ne')
        (stripExp_ne_zero p.1 p.2) hzero
    · linarith [finiteCenter_gap d hε hε₁ hj0 hi hij, quadrilateralInputRadius_pos d hε]

/-- The actual centered half-strip at each quadrilateral end. -/
def quadrilateralCayleyEndChart (d : NormalizedDomain 3) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (i : Fin 4) :
    StripLikeEnd d.val i := by
  let j : Fin 2 := if i = 0 then 0 else 1
  refine centeredEndChart d.val i j (quadrilateralCayleyCenter d i) (quadrilateralCayleyRadius d ε i)
    (cayleyRadius_pos d hε i) ?_ ?_ (centeredStrip_mapsTo d hε hε₁ i)
  · by_cases h : i = 0 <;> simp [j, h]
  · by_cases h : i = 0
    · subst i
      exact normalizedOutput_one d
    · change d.val.puncture i = if j = 0 then 1 else cayley (quadrilateralCayleyCenter d i : ℂ)
      simpa only [j, ite_eq_right h, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using finitePuncture_cayley d h

theorem quadrilateralCayleyEndChart_apply (d : NormalizedDomain 3) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (i : Fin 4) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (quadrilateralCayleyEndChart d ε hε hε₁ i).toFun p =
      centeredStrip (quadrilateralCayleyCenter d i) (quadrilateralCayleyRadius d ε i) p := by
  unfold quadrilateralCayleyEndChart
  exact centeredEndChart_apply _ _ _ _ _ _ _ _ _ hp

private theorem output_input_noIntersection (d : NormalizedDomain 3) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {i : Fin 4} {w : ℂ}
    (ho : quadrilateralOutputRadius ε ≤ ‖w - (a : ℂ)‖)
    (hi : ‖w - (quadrilateralCayleyCenter d i : ℂ)‖ ≤ quadrilateralInputRadius d ε) : False := by
  have h : ‖w - (a : ℂ)‖ ≤ ‖w - (quadrilateralCayleyCenter d i : ℂ)‖ +
      ‖(quadrilateralCayleyCenter d i : ℂ) - (a : ℂ)‖ := by
    rw [← sub_add_sub_cancel w (quadrilateralCayleyCenter d i : ℂ) (a : ℂ)]
    exact norm_add_le _ _
  linarith [fromAnchor_norm_le_gap d i, inputRadius_le_gap d hε hε₁,
    quadrilateralOutputRadius_gt ε hε, oneNodeCayleyGap_pos]

theorem quadrilateralCayleyEndChart_separated (d : NormalizedDomain 3) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    Pairwise fun i j ↦ Disjoint
      ((quadrilateralCayleyEndChart d ε hε hε₁ i).toFun '' endHalfStrip (decide (i = 0)))
      ((quadrilateralCayleyEndChart d ε hε hε₁ j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨p, hp, hP⟩ := hz₁
  obtain ⟨q, hq, hQ⟩ := hz₂
  rw [quadrilateralCayleyEndChart_apply d ε hε hε₁ i hp.2] at hP
  rw [quadrilateralCayleyEndChart_apply d ε hε hε₁ j hq.2] at hQ
  by_cases hi : i = 0
  · have hj : j ≠ 0 := fun h ↦ hij (hi.trans h.symm)
    have h₁ := outputDisplacement d hε i hi hp
    have h₂ := inputDisplacement d hε j hj hq
    rw [hP] at h₁
    rw [hQ] at h₂
    exact output_input_noIntersection d hε hε₁ h₁ h₂
  · by_cases hj : j = 0
    · have h₁ := inputDisplacement d hε i hi hp
      have h₂ := outputDisplacement d hε j hj hq
      rw [hP] at h₁
      rw [hQ] at h₂
      exact output_input_noIntersection d hε hε₁ h₂ h₁
    · have h₁ := inputDisplacement d hε i hi hp
      have h₂ := inputDisplacement d hε j hj hq
      rw [hP] at h₁
      rw [hQ] at h₂
      let w := halfPlaneCoordinate z
      have htriangle : ‖(quadrilateralCayleyCenter d i : ℂ) - (quadrilateralCayleyCenter d j : ℂ)‖ ≤
          ‖(quadrilateralCayleyCenter d i : ℂ) - w‖ + ‖w - (quadrilateralCayleyCenter d j : ℂ)‖ := by
        rw [← sub_add_sub_cancel (quadrilateralCayleyCenter d i : ℂ) w (quadrilateralCayleyCenter d j : ℂ)]
        exact norm_add_le _ _
      rw [norm_sub_rev (quadrilateralCayleyCenter d i : ℂ) w] at htriangle
      change ‖w - (quadrilateralCayleyCenter d i : ℂ)‖ ≤ _ at h₁
      change ‖w - (quadrilateralCayleyCenter d j : ℂ)‖ ≤ _ at h₂
      linarith [finiteCenter_gap d hε hε₁ hi hj hij, quadrilateralInputRadius_pos d hε]

end JainFirst.NativeInterface.V2
