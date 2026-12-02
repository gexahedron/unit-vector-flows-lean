module

public import JainFirst.Floer.ExplicitPolygonExpansion
public import JainFirst.Floer.PolygonExpandedFamily
public import JainFirst.Unconditional.Polygon.Caps.InputCapPlanes
public import JainFirst.Unconditional.Polygon.Caps.OutputCapPlanes
public import JainFirst.DiscBoundaryExpansionTopology
public import TauCeti.Topology.Circle.Loop
public import TauCeti.Topology.Circle.Degree
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Piecewise
import all JainFirst.DiscBoundaryExpansionBoundary
import all JainFirst.Floer.Cards.ClassInvariant3Collars
import all JainFirst.Floer.PolygonFilling

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace JainFirst.Unconditional.Polygon.Index

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2.MarkedAffineSplice
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps

section SourceOrientation

open DiscBoundaryExpansion
open scoped unitInterval

@[expose] def radialPoint (r : ChordInterval) (w : Circle) : closedDisc :=
  ⟨(r : ℝ) • (w : ℂ), by
    apply mem_closedBall_zero_iff.mpr
    rw [norm_smul, Circle.norm_coe, Real.norm_of_nonneg r.property.1, mul_one]
    exact r.property.2⟩

private theorem continuous_radialPoint : Continuous (fun p : ChordInterval × Circle ↦ radialPoint p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- A collapse into the expanded source has boundary degree one if its only zero is the centre,
and it agrees with the explicit expansion on one sufficiently small concentric circle. -/
theorem circleDegree_sourceCollapse_eq_one {n : ℕ} (d : PolygonDomain n)
    (f : C(closedDisc, closedDisc)) (b : C(Circle, Circle))
    (hb : ∀ w, (b w : ℂ) = (f (boundaryInclusion w) : ℂ))
    (hzero : ∀ w : closedDisc, (w : ℂ) ≠ 0 → (f w : ℂ) ≠ 0)
    (r : ChordInterval) (hr₀ : 0 < (r : ℝ)) (hr₁ : (r : ℝ) < 1)
    (hinner : ∀ w, (f (radialPoint r w) : ℂ) = expandPoint d (radialPoint r w)) :
    Circle.degree b.toBasedLoop = 1 := by
  have hradMem (t : ChordInterval) :
      (r : ℝ) + (1 - (r : ℝ)) * (t : ℝ) ∈ Icc (0 : ℝ) 1 := by
    have h₀ := mul_nonneg (sub_nonneg.mpr r.property.2) t.property.1
    have h₁ := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr r.property.2)
    exact ⟨by linarith [r.property.1], by linarith⟩
  let radius (t : ChordInterval) : ChordInterval :=
    ⟨(r : ℝ) + (1 - (r : ℝ)) * (t : ℝ), hradMem t⟩
  have hradC : Continuous radius := (by fun_prop : Continuous fun t : ChordInterval ↦
    (r : ℝ) + (1 - (r : ℝ)) * (t : ℝ)).subtype_mk _
  have hradius (t : ChordInterval) : 0 < (radius t : ℝ) :=
    lt_of_lt_of_le hr₀ (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr r.property.2) t.property.1))
  have hr0 : radius 0 = r := Subtype.ext (by simp [radius])
  have hr1 : radius 1 = 1 := Subtype.ext (by simp [radius])
  let F : C(ChordInterval × Circle, ℂ) :=
    ⟨fun p ↦ (f (radialPoint (radius p.1) p.2) : ℂ),
      continuous_subtype_val.comp (f.continuous.comp
        (continuous_radialPoint.comp ((hradC.comp continuous_fst).prodMk continuous_snd)))⟩
  have hne (p : ChordInterval × Circle) : F p ≠ 0 := by
    apply hzero
    change (radius p.1 : ℝ) • (p.2 : ℂ) ≠ 0
    exact smul_ne_zero (hradius p.1).ne' (Circle.coe_ne_zero p.2)
  let g : C(Circle, ℂ) := F.comp ⟨fun w ↦ ((0 : ChordInterval), w), continuous_const.prodMk continuous_id⟩
  let a : C(Circle, Circle) := TauCeti.normalizeToSphere g g.continuous (fun w ↦ hne (0,w))
  have ha (w : Circle) : (a w : ℂ) = F (0,w) / ‖F (0,w)‖ := by
    change ((TauCeti.normalizeToSphere g g.continuous (fun x ↦ hne (0,x)) w : Metric.sphere (0 : ℂ) 1) : ℂ) = _
    rw [TauCeti.coe_normalizeToSphere_apply, NormedSpace.normalize, Complex.real_smul,
      Complex.ofReal_inv, inv_mul_eq_div]
    rfl
  have hb₁ (w : Circle) : (b w : ℂ) = F (1,w) / ‖F (1,w)‖ := by
    have hx : radialPoint (radius 1) w = boundaryInclusion w := by
      rw [hr1]
      apply Subtype.ext
      change (1 : ℝ) • (w : ℂ) = (w : ℂ)
      exact one_smul ℝ (w : ℂ)
    change (b w : ℂ) = (f (radialPoint (radius 1) w) : ℂ) /
      ‖(f (radialPoint (radius 1) w) : ℂ)‖
    rw [hx, ← hb w, Circle.norm_coe, Complex.ofReal_one, div_one]
  have hdeg := Circle.degree_eq_of_homotopy_div_norm a.toBasedLoop b.toBasedLoop
    (F.comp ((ContinuousMap.id ChordInterval).prodMap unitToCircle))
    (fun p ↦ hne (p.1, unitToCircle p.2))
    (fun t ↦ by simpa [ContinuousMap.toBasedLoop_apply] using ha (unitToCircle t))
    (fun t ↦ by simpa [ContinuousMap.toBasedLoop_apply] using hb₁ (unitToCircle t))
    (fun s ↦ by simp [unitToCircle_zero, unitToCircle_one])
  rw [← hdeg]
  let θ (t : ChordInterval) := rotationAngle d + angleMap d.angle (r : ℝ) (2 * Real.pi * (t : ℝ))
  have hθ : Continuous θ := continuous_const.add
    ((continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_angleMap d.angle r.property.1 hr₁ t).continuousAt).comp (by fun_prop))
  have hθa (t : ChordInterval) : Circle.exp (θ t) = a (unitToCircle t) := by
    apply Subtype.ext
    have hp : (radialPoint r (unitToCircle t) : ℂ) = point (r : ℝ) (2 * Real.pi * (t : ℝ)) := by
      simp [radialPoint, unitToCircle_apply, Circle.coe_exp, Complex.real_smul, point]
    have he : F (0, unitToCircle t) = point (r : ℝ) (θ t) := by
      change (f (radialPoint (radius 0) (unitToCircle t)) : ℂ) = _
      rw [hr0, hinner, hp, expandPoint_circle]
    rw [ha]
    change (Circle.exp (θ t) : ℂ) =
      F (0, unitToCircle t) / ‖F (0, unitToCircle t)‖
    rw [he, norm_point r.property.1, Circle.coe_exp, point]
    exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hr₀.ne')).2 (mul_comm _ _)
  have hθ' : θ 1 - θ 0 = 2 * Real.pi := by
    dsimp [θ]
    simp only [mul_one, mul_zero]
    rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by simp, angleMap_add_two_pi]
    ring
  exact Circle.degree_eq_of_sub_eq a.toBasedLoop hθ
    (fun t ↦ (hθa t).trans (a.toBasedLoop_apply t).symm) (by simpa using hθ')

end SourceOrientation

section DegreeReparametrization

open scoped unitInterval

/-- Precomposition by a circle map of degree one preserves the degree
of every phase loop. -/
theorem circleDegree_comp_of_one (f g : C(Circle, Circle)) (hg : Circle.degree g.toBasedLoop = 1) :
    Circle.degree (f.comp g).toBasedLoop = Circle.degree f.toBasedLoop := by
  obtain ⟨θ,hθ⟩ := Circle.exists_lift g.toBasedLoop
  have hθend : θ 1 - θ 0 = 2 * Real.pi := by
    simpa [hg] using Circle.sub_eq_degree_mul g.toBasedLoop θ.continuous hθ
  let shift (p : ChordInterval × ChordInterval) : ℝ :=
    (1 - (p.1 : ℝ)) * θ p.2 + (p.1 : ℝ) * (θ 0 + 2 * Real.pi * (p.2 : ℝ))
  let F : C(ChordInterval × ChordInterval, Circle) :=
    ⟨fun p ↦ f (Circle.exp (shift p)),
      f.continuous.comp (Circle.exp.continuous.comp (by unfold shift; fun_prop))⟩
  let g' : C(Circle, Circle) := ⟨fun w ↦ f (Circle.exp (θ 0) * w), f.continuous.comp (by fun_prop)⟩
  have hloop (s : ChordInterval) : F (s,0) = F (s,1) := by
    have he : shift (s,1) = shift (s,0) + 2 * Real.pi := by
      dsimp [shift]
      simp only [mul_one, mul_zero, add_zero]
      rw [show θ 1 = θ 0 + 2 * Real.pi by linarith]
      ring
    simp only [F, ContinuousMap.coe_mk, he, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hstep := Circle.degree_eq_of_homotopy (f.comp g).toBasedLoop g'.toBasedLoop F
    (fun t ↦ by
      rw [ContinuousMap.toBasedLoop_apply]
      change f (Circle.exp (shift (0,t))) = f (g (unitToCircle t))
      have he : shift (0,t) = θ t := by simp [shift]
      rw [he, hθ t, ContinuousMap.toBasedLoop_apply])
    (fun t ↦ by
      rw [ContinuousMap.toBasedLoop_apply]
      change f (Circle.exp (shift (1,t))) = f (Circle.exp (θ 0) * unitToCircle t)
      rw [unitToCircle_apply]
      simp [shift, Circle.exp_add]) hloop
  let H : C(ChordInterval × ChordInterval, Circle) :=
    ⟨fun p ↦ f (Circle.exp ((1 - (p.1 : ℝ)) * θ 0) * unitToCircle p.2),
      f.continuous.comp (by fun_prop)⟩
  have hlast := Circle.degree_eq_of_homotopy g'.toBasedLoop f.toBasedLoop H
    (fun t ↦ by rw [ContinuousMap.toBasedLoop_apply]; simp [H, g'])
    (fun t ↦ by simp [H, ContinuousMap.toBasedLoop_apply])
    (fun s ↦ by simp [H, unitToCircle_zero, unitToCircle_one])
  exact hstep.trans hlast

end DegreeReparametrization

section CapCoordinates

/-- The oriented time assigned to a real cap coordinate. -/
@[expose] def capChordParameter (x : ℝ) : ChordInterval :=
  ⟨Real.arccos (-x) / Real.pi,
    div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
    (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩

@[fun_prop] theorem continuous_capChordParameter : Continuous capChordParameter :=
  ((Real.continuous_arccos.comp continuous_neg).div_const _).subtype_mk _

@[simp] theorem capChordParameter_neg_cos (t : ChordInterval) :
    capChordParameter (- Real.cos (Real.pi * (t : ℝ))) = t := by
  apply Subtype.ext
  change Real.arccos (-(-Real.cos (Real.pi * (t : ℝ)))) / Real.pi = (t : ℝ)
  rw [neg_neg, Real.arccos_cos (mul_nonneg Real.pi_pos.le t.property.1)
    (by simpa using mul_le_mul_of_nonneg_left t.property.2 Real.pi_pos.le),
    mul_comm, mul_div_cancel_right₀ _ Real.pi_ne_zero]

theorem neg_cos_capChordParameter {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    - Real.cos (Real.pi * (capChordParameter x : ℝ)) = x := by
  change - Real.cos (Real.pi * (Real.arccos (-x) / Real.pi)) = x
  rw [mul_comm, div_mul_cancel₀ _ Real.pi_ne_zero,
    Real.cos_arccos (by linarith [hx.2]) (by linarith [hx.1]), neg_neg]

@[simp] theorem capChordParameter_zero : (capChordParameter 0 : ℝ) = 1 / 2 := by
  change Real.arccos (-0) / Real.pi = 1 / 2
  rw [neg_zero, Real.arccos_zero]
  field_simp

/-- Positive collar time is already counterclockwise, including at the output end. -/
theorem capCoordinate_positivePoint {n : ℕ} {d : PolygonDomain n} {hn : 1 ≤ n}
    (R : AffineEndRadii d hn) (i : Fin (n + 1)) (L s : ℝ) (t : ChordInterval) :
    (if i = 0 then outputCapCoordinate R L ((R.chart i).positivePoint s t)
      else inputCapCoordinate R i L ((R.chart i).positivePoint s t)) =
      -Real.exp (Real.pi * (L - s)) * Real.cos (Real.pi * (t : ℝ)) := by
  have hq : (s, (t : ℝ)) ∈ closedStrip := t.property
  by_cases hi : i = 0
  · subst i
    simp only [↓reduceIte, StripLikeEnd.positivePoint]
    have hp : (-s,1 - (t : ℝ)) ∈ closedStrip := by
      change 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1
      exact ⟨by linarith [t.property.2], by linarith [t.property.1]⟩
    rw [R.chart_apply 0 hp]
    exact outputCapCoordinate_strip R L hq
  · simp [hi, StripLikeEnd.positivePoint]
    rw [R.chart_apply i hq]
    simpa only [neg_mul] using inputCapCoordinate_strip R i L hq

end CapCoordinates

section CollarCoordinates

local notation "Square" => (ChordInterval × ChordInterval)

/-- Affine stretching of the longitudinal collar between its fixed outer
shoulder and the finite cap seam. The cap itself is collapsed to the end arc. -/
@[expose] def collapsedCollarRadius (b l : ℝ) (r : ChordInterval) : ChordInterval :=
  chordParameter (min (r : ℝ) (b * ((r : ℝ) - l) / (b - l)))

@[fun_prop] theorem continuous_collapsedCollarRadius (b l : ℝ) :
    Continuous (collapsedCollarRadius b l) := by
  exact (continuous_projIcc (h := zero_le_one)).comp
    (continuous_subtype_val.min ((continuous_const.mul (continuous_subtype_val.sub continuous_const)).div_const _))

theorem collapsedCollarRadius_eq_self {b l : ℝ} (hl : 0 ≤ l) (hlb : l < b)
    {r : ChordInterval} (hbr : b ≤ (r : ℝ)) : collapsedCollarRadius b l r = r := by
  have h : (r : ℝ) ≤ b * ((r : ℝ) - l) / (b - l) := by
    apply (le_div_iff₀ (sub_pos.mpr hlb)).2
    nlinarith only [mul_nonneg hl (sub_nonneg.mpr hbr : 0 ≤ (r : ℝ) - b)]
  rw [collapsedCollarRadius, min_eq_left h]
  exact projIcc_of_mem zero_le_one r.property

theorem collapsedCollarRadius_eq_zero {b l : ℝ} (hl : 0 ≤ l) (hlb : l < b)
    {r : ChordInterval} (hr : (r : ℝ) ≤ l) : collapsedCollarRadius b l r = 0 := by
  have h := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (hl.trans hlb.le) (sub_nonpos.mpr hr)) (sub_nonneg.mpr hlb.le)
  rw [collapsedCollarRadius]
  exact projIcc_of_le_left _ ((min_le_right _ _).trans h)

theorem collapsedCollarRadius_ne_zero {b l : ℝ} (hl : 0 ≤ l) (hlb : l < b)
    {r : ChordInterval} (hr : l < (r : ℝ)) : collapsedCollarRadius b l r ≠ 0 := by
  have h : 0 < min (r : ℝ) (b * ((r : ℝ) - l) / (b - l)) :=
    lt_min (hl.trans_lt hr) (div_pos (mul_pos (hl.trans_lt hlb) (sub_pos.mpr hr)) (sub_pos.mpr hlb))
  intro he
  have ha := congrArg Subtype.val he
  change (chordParameter (min (r : ℝ) (b * ((r : ℝ) - l) / (b - l))) : ℝ) = 0 at ha
  rw [Set.coe_projIcc, min_eq_right ((min_le_left _ _).trans r.property.2), max_eq_right h.le] at ha
  exact h.ne' ha

/-- The angular coordinate of the affine cap matches the positive strip time at its seam. -/
@[expose] def collapsedCollarTime (l : ℝ) (r t : ChordInterval) : ChordInterval :=
  capChordParameter (-min 1 (((r : ℝ) / l) ^ Real.pi) * Real.cos (Real.pi * (t : ℝ)))

@[fun_prop] theorem continuous_collapsedCollarTime (l : ℝ) :
    Continuous (fun p : Square ↦ collapsedCollarTime l p.1 p.2) := by
  have hpow : Continuous (fun p : Square ↦ (((p.1 : ℝ) / l) ^ Real.pi)) :=
    (Real.continuous_rpow_const Real.pi_pos.le).comp
      ((continuous_subtype_val.comp continuous_fst).div_const l)
  have hcos : Continuous (fun p : Square ↦ Real.cos (Real.pi * (p.2 : ℝ))) :=
    Real.continuous_cos.comp (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
  exact continuous_capChordParameter.comp ((continuous_const.min hpow).neg.mul hcos)

theorem collapsedCollarTime_of_le {l : ℝ} (hl : 0 < l) {r : ChordInterval}
    (hr : l ≤ (r : ℝ)) (t : ChordInterval) : collapsedCollarTime l r t = t := by
  have h : 1 ≤ ((r : ℝ) / l) ^ Real.pi := Real.one_le_rpow ((le_div_iff₀ hl).2 (by simpa)) Real.pi_pos.le
  simp [collapsedCollarTime, min_eq_left h, capChordParameter_neg_cos]

@[simp] theorem collapsedCollarTime_zero (l : ℝ) (t : ChordInterval) :
    collapsedCollarTime l 0 t = capChordParameter 0 := by
  simp [collapsedCollarTime, Real.zero_rpow Real.pi_ne_zero]

theorem collapsedCollarTime_at_cap {L : ℝ} {r : ChordInterval} (hr : r ≠ 0)
    (hcap : (r : ℝ) ≤ Real.exp (-L)) (t : ChordInterval) :
    collapsedCollarTime (Real.exp (-L)) r t =
      capChordParameter (- Real.exp (Real.pi * (L - (-Real.log (r : ℝ)))) *
        Real.cos (Real.pi * (t : ℝ))) := by
  have hr' : 0 < (r : ℝ) := lt_of_le_of_ne r.property.1 (fun h ↦ hr (Subtype.ext h.symm))
  have hL : 0 < Real.exp (-L) := Real.exp_pos _
  have h₁ : ((r : ℝ) / Real.exp (-L)) ^ Real.pi ≤ 1 :=
    Real.rpow_le_one (div_nonneg hr'.le hL.le) ((div_le_iff₀ hL).2 (by simpa)) Real.pi_pos.le
  rw [collapsedCollarTime, min_eq_right h₁,
    Real.rpow_def_of_pos (div_pos hr' hL), Real.log_div hr'.ne' hL.ne', Real.log_exp]
  ring_nf

end CollarCoordinates

end JainFirst.Unconditional.Polygon.Index

#print axioms JainFirst.Unconditional.Polygon.Index.circleDegree_sourceCollapse_eq_one
#print axioms JainFirst.Unconditional.Polygon.Index.circleDegree_comp_of_one
#print axioms JainFirst.Unconditional.Polygon.Index.capCoordinate_positivePoint
#print axioms JainFirst.Unconditional.Polygon.Index.collapsedCollarTime_at_cap
