module

public import JainFirst.LaurentCornerDescent

/-! # Iterating the regular reductions on finite curved matrices -/

public noncomputable section
namespace JainFirst.LaurentCorners
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {R ι : Type} [CommRing R] [DecidableEq ι]
  (J : Finset ι → Ideal R) [∀ s, CharP (R ⧸ J s) 2] (t : ι → R)
  (inc : ∀ s i, J s ≤ J (insert i s))
local notation "red" => fun s => Ideal.Quotient.mk (J s)

/-- Induction invariant for the two endomorphism classes and their mixed projection. -/
theorem cornerTower {m n : ℕ} {a e : Mat m m R} {b f : Mat n n R} {w : R}
    (empty : J ∅ = ⊥)
    (regular : ∀ s i, i ∉ s → Function.Injective (red s (t i) * ·))
    (kernel : ∀ s i x, Ideal.Quotient.factor (inc s i) x = 0 ↔ ∃ y, x = red s (t i) * y)
    (ha : a*a=w • 1) (hb : b*b=w • 1) (he : Projection a e) (hf : Projection b f)
    (ka : ∀ i, ∃ h, differential a a h = t i ^ 2 • 1)
    (kb : ∀ i, ∃ h, differential b b h = t i ^ 2 • 1)
    (ne : ¬ Boundary a a e) (nf : ¬ Boundary b b f) (hv : VanishingCorner (a := a) (b := b) e f)
    (s : Finset ι) :
    (¬ Boundary (a.map (red s)) (a.map (red s)) (e.map (red s))) ∧
    (¬ Boundary (b.map (red s)) (b.map (red s)) (f.map (red s))) ∧
    VanishingCorner (a := a.map (red s)) (b := b.map (red s)) (e.map (red s)) (f.map (red s)) := by
  induction s using Finset.induction_on with
  | empty =>
    have bij : Function.Bijective (Ideal.Quotient.mk (J ∅)) :=
      ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (Ideal.mk_ker.trans empty), Ideal.Quotient.mk_surjective⟩
    exact ⟨fun h => ne (reflectBoundary (red ∅) bij (a := a) (b := a) (x := e) h),
      fun h => nf (reflectBoundary (red ∅) bij (a := b) (b := b) (x := f) h),
      vanishingCorner_iso (red ∅) bij (a := a) (b := b) hv⟩
  | @insert i s hi ih =>
    let η := Ideal.Quotient.factor (inc s i)
    have curved {l : ℕ} (d : Mat l l R) (hd : d*d=w • 1) :
        d.map (red s)*d.map (red s) = red s w • 1 := by
      rw [← Matrix.map_mul, hd, map_smul_matrix (red s) w (1 : Mat l l R)]; simp
    have hom {l : ℕ} (d u : Mat l l R) (hu : differential d d u = t i^2 • 1) :
        differential (d.map (red s)) (d.map (red s)) (u.map (red s)) = (red s (t i))^2 • 1 := by
      rw [← mapD, hu, map_smul_matrix (red s) (t i^2) (1 : Mat l l R), map_pow]; simp
    obtain ⟨u,hu⟩ := ka i
    obtain ⟨v,hv'⟩ := kb i
    have surj := Ideal.Quotient.factor_surjective (inc s i)
    have reg := regular s i hi
    have ker := kernel s i
    have lift {l j : ℕ} (x : Mat l j R) : (x.map (red s)).map η = x.map (red (insert i s)) :=
      Matrix.ext fun a b => Ideal.Quotient.factor_mk (inc s i) (x a b)
    have one := projection_survives η (a := a.map (red s)) (e := e.map (red s))
      (curved a ha) (projection_map (red s) he) (hom a u hu) reg surj ker ih.1
    have two := projection_survives η (a := b.map (red s)) (e := f.map (red s))
      (curved b hb) (projection_map (red s) hf) (hom b v hv') reg surj ker ih.2.1
    have mixed := vanishingCorner_map η (a := a.map (red s)) (b := b.map (red s))
      (e := e.map (red s)) (f := f.map (red s)) (curved a ha) (curved b hb)
      (projection_map (red s) he) (projection_map (red s) hf) reg surj ker ih.2.2
    exact ⟨by simpa only [lift] using one, by simpa only [lift] using two, by simpa only [lift] using mixed⟩
end JainFirst.LaurentCorners
