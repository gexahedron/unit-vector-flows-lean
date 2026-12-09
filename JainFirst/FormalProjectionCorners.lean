module

public import Mathlib.Algebra.CharP.Algebra
public import JainFirst.LocalMatrixSurvival
public import JainFirst.LaurentCornerDescent
public import JainFirst.LaurentResidueCorner
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-! # Projection corners for an arbitrary formal potential with zero constant term -/

public noncomputable section
open Matrix
namespace JainFirst.LaurentCorners

variable {k : Type} [Field k] [CharP k 2]
set_option backward.isDefEq.respectTransparency false

instance formalSeriesCharP (n : ℕ) : CharP (MvPowerSeries (Fin n) k) 2 :=
  charP_of_injective_algebraMap (algebraMap k (MvPowerSeries (Fin n) k)).injective 2

private theorem map_square {R S : Type} [CommRing R] [CommRing S]
    (ρ : R →+* S) {w : R} {n : ℕ} {a : Mat n n R} (ha : a*a = w • 1) :
    a.map ρ * a.map ρ = ρ w • 1 := by
  rw [← Matrix.map_mul, ha, map_smul_matrix, Matrix.map_one _ (map_zero ρ) (map_one ρ)]

/-- A nonzero homotopy idempotent survives direct specialization at the origin. -/
theorem projection_survives_constantCoeff {d m : ℕ} {w : MvPowerSeries (Fin d) k}
    {a e : Mat m m (MvPowerSeries (Fin d) k)} (ha : a*a = w • 1) (he : Projection a e)
    (hn : ¬ Boundary a a e) :
    ¬ Boundary (a.map MvPowerSeries.constantCoeff) (a.map MvPowerSeries.constantCoeff)
      (e.map MvPowerSeries.constantCoeff) := by
  let ρ : MvPowerSeries (Fin d) k →+* k := MvPowerSeries.constantCoeff
  rintro ⟨h₀, hh₀⟩
  obtain ⟨h,hh⟩ := mapSurj ρ (fun x => ⟨MvPowerSeries.C x, MvPowerSeries.constantCoeff_C x⟩) h₀
  let z := e - differential a a h
  have hz : z.map ρ = 0 := by
    have mapped := (mapD ρ a a h).trans (hh ▸ hh₀)
    ext i j
    simpa [z] using (sub_eq_zero.mpr (congrFun (congrFun mapped i) j).symm)
  apply hn
  apply LocalMatrixSurvival.projection_boundary_of_unit_complement (dLinear a a)
    (differential_mul a a a) he.1 (z := z) _ he.2
  · exact ⟨h, by change differential a a h = e - (e - differential a a h); abel⟩
  · exact LocalMatrixSurvival.isUnit_one_sub_of_map_zero ρ
      (fun x hx => MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hx)) hz
  · change differential a a (e - differential a a h) = 0
    rw [← show (dLinear a a) (e - differential a a h) = differential a a (e - differential a a h) from rfl,
      map_sub]
    exact sub_eq_zero.mpr (he.1.trans (differential_sq ha ha h).symm)

/-- Only vanishing of the mixed corner is descended along the regular parameters. -/
theorem vanishingCorner_constantCoeff (d : ℕ) {w : MvPowerSeries (Fin d) k}
    {m n : ℕ} {a e : Mat m m (MvPowerSeries (Fin d) k)}
    {b f : Mat n n (MvPowerSeries (Fin d) k)}
    (ha : a*a = w • 1) (hb : b*b = w • 1) (he : Projection a e) (hf : Projection b f)
    (van : VanishingCorner (a := a) (b := b) e f) :
    VanishingCorner (a := a.map MvPowerSeries.constantCoeff) (b := b.map MvPowerSeries.constantCoeff)
      (e.map MvPowerSeries.constantCoeff) (f.map MvPowerSeries.constantCoeff) := by
  classical
  induction d with
  | zero =>
    let E := (MvPowerSeries.isEmptyEquiv (Fin 0) k).toRingEquiv
    exact vanishingCorner_iso E.toRingHom E.bijective van
  | succ d ih =>
    let E := MvPowerSeries.finSuccEquiv k d
    let ρ := PowerSeries.constantCoeff.comp E.toRingHom
    let t : MvPowerSeries (Fin (d+1)) k := E.symm PowerSeries.X
    have Et : E t = PowerSeries.X := E.apply_symm_apply _
    have reg : Function.Injective (t * ·) := by
      intro x y h
      apply E.injective
      apply PowerSeries.X_mul_injective
      simpa only [map_mul, Et] using congrArg E h
    have surj : Function.Surjective ρ := fun y =>
      ⟨E.symm (PowerSeries.C y), by simp [ρ]⟩
    have ker (x) : ρ x = 0 ↔ ∃ y, x = t*y := by
      change PowerSeries.constantCoeff (E x) = 0 ↔ _
      rw [← PowerSeries.X_dvd_iff]
      constructor
      · rintro ⟨z,hz⟩
        exact ⟨E.symm z, E.injective (by simpa [Et] using hz)⟩
      · rintro ⟨y,rfl⟩
        exact ⟨E y, by simp [Et]⟩
    have coeff (x : MvPowerSeries (Fin (d+1)) k) : (ρ x).constantCoeff = x.constantCoeff := by
      change MvPowerSeries.constantCoeff (PowerSeries.constantCoeff (E x)) = _
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        MvPowerSeries.coeff_coeff_finSuccEquiv]
      simp [MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    have mapped {r s : ℕ} (x : Mat r s (MvPowerSeries (Fin (d+1)) k)) :
        (x.map ρ).map MvPowerSeries.constantCoeff = x.map MvPowerSeries.constantCoeff :=
      Matrix.ext fun i j => coeff (x i j)
    simpa only [mapped] using ih (map_square ρ ha) (map_square ρ hb)
      (projection_map ρ he) (projection_map ρ hf) (vanishingCorner_map ρ ha hb he hf reg surj ker van)

/-- Two nonzero finite formal projections have a nonzero mixed corner. -/
theorem formalCorner (d : ℕ) {w : MvPowerSeries (Fin d) k} (hw : w.constantCoeff = 0)
    {m n : ℕ} {a e : Mat m m (MvPowerSeries (Fin d) k)}
    {b f : Mat n n (MvPowerSeries (Fin d) k)}
    (ha : a*a = w • 1) (hb : b*b = w • 1) (he : Projection a e) (hf : Projection b f)
    (ne : ¬ Boundary a a e) (nf : ¬ Boundary b b f) : ¬ VanishingCorner (a := a) (b := b) e f := by
  let ρ : MvPowerSeries (Fin d) k →+* k := MvPowerSeries.constantCoeff
  exact fun van => residueCorner (by simpa only [ρ, hw, zero_smul] using map_square ρ ha)
    (by simpa only [ρ, hw, zero_smul] using map_square ρ hb)
    (projection_map ρ he).1 (projection_map ρ hf).1
    (projection_survives_constantCoeff ha he ne) (projection_survives_constantCoeff hb hf nf)
    (vanishingCorner_constantCoeff d ha hb he hf van)

end JainFirst.LaurentCorners
