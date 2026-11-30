module

public import JainFirst.LaurentResidueCorner
public import JainFirst.LaurentCornerTower
import all JainFirst.LaurentCornerParameters
import all JainFirst.EquatorCompletion
import all JainFirst.EquatorJacobian

/-! # Nonzero mixed corners over the equator Laurent ring -/

public noncomputable section
namespace JainFirst.LaurentCorners
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 3000
open Matrix EquatorJacobian
open scoped Classical

variable {k ι : Type} [Field k] [CharP k 2] [Fintype ι] (roots : ι → kˣ) {q : ι → k}
  (hroot : ∀ i, (roots i : k)^2 = q i)
local notation "S" => Laurent ι k
local notation "Jₛ" => parameterIdeal roots
local notation "t" => criticalParameter roots
local notation "W" => laurentPotential q

omit [CharP k 2] [Fintype ι] in
private theorem ideal_mono {s u : Set ι} (h : s ⊆ u) : Jₛ s ≤ Jₛ u :=
  Ideal.span_mono (Set.image_mono h)

omit [CharP k 2] [Fintype ι] in
private theorem transition_kernel (s : Set ι) (i : ι) (x : S ⧸ Jₛ s) :
    Ideal.Quotient.factor (ideal_mono roots (Set.subset_insert i s)) x = 0 ↔
      ∃ y, x = Ideal.Quotient.mk _ (t i) * y := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
  change x ∈ Ideal.span (t '' insert i s) ↔ _
  rw [Set.image_insert_eq, Ideal.mem_span_insert]
  constructor
  · rintro ⟨y,z,hz,rfl⟩
    refine ⟨Ideal.Quotient.mk _ y, ?_⟩
    rw [map_add, map_mul, (Ideal.Quotient.eq_zero_iff_mem.mpr (show z ∈ Jₛ s from hz)), add_zero]
    exact _root_.mul_comm (G := S ⧸ Jₛ s) _ _
  · rintro ⟨v,hv⟩
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective v
    refine ⟨y, x - y*t i, ?_, by abel⟩
    apply (Ideal.Quotient.eq_zero_iff_mem (I := Jₛ s)).mp
    rw [map_sub, map_mul, hv, sub_eq_zero]
    exact _root_.mul_comm (G := S ⧸ Jₛ s) _ _

private theorem scalarMatrix {R : Type} [CommRing R] {n : ℕ} (w : R) :
    w • (1 : Mat n n R) = Matrix.scalar _ w := by
  ext i j
  by_cases e : i = j <;> simp [Matrix.scalar, Matrix.diagonal, e]

include hroot
/-- Differentiate before making any quotient and carry the resulting matrix homotopy along. -/
theorem parameterHomotopy {n : ℕ} (a : Mat n n S) (ha : a*a=W • 1) (i : ι) :
    ∃ h, differential a a h = t i ^ 2 • 1 := by
  let δ := laurentPartial (K := k) i
  have hd := MatrixDerivativeHomotopy.derivative_nullhomotopy δ.toLinearMap.toAddMonoidHom
    (fun x y => by simp [smul_eq_mul, _root_.mul_comm, add_comm])
    a W (ha.trans (scalarMatrix W))
  refine ⟨(laurentCoordinate (K := k) i : S)^2 • a.map δ, ?_⟩
  rw [differential_smul]
  change _ • (a * a.map δ + a.map δ * a) = _
  rw [show a*a.map δ + a.map δ*a = Matrix.scalar _ (δ W) from hd,
    ← scalarMatrix, smul_smul]
  exact congrArg (fun z : S => z • (1 : Mat n n S)) (square_mul_partial roots hroot i)

/-- Finite Laurent factorizations with two nonzero homotopy idempotents have a nonzero total corner. -/
theorem laurentCorner {m n : ℕ} {a e : Mat m m S} {b f : Mat n n S}
    (ha : a*a=W • 1) (hb : b*b=W • 1) (he : Projection a e) (hf : Projection b f)
    (ne : ¬ Boundary a a e) (nf : ¬ Boundary b b f) :
    ¬ VanishingCorner (a := a) (b := b) e f := by
  classical
  intro hv
  let J (s : Finset ι) := Jₛ (s : Set ι)
  have inc (s : Finset ι) (i : ι) : J s ≤ J (insert i s) := ideal_mono roots
    (fun x hx => Finset.mem_insert_of_mem hx)
  have empty : J ∅ = ⊥ := by simp [J, parameterIdeal]
  have ker (s : Finset ι) (i : ι) (x : S ⧸ J s) :
      Ideal.Quotient.factor (inc s i) x = 0 ↔ ∃ y, x = Ideal.Quotient.mk _ (t i) * y := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    have h := transition_kernel roots (s : Set ι) i (Ideal.Quotient.mk _ x)
    rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at h
    simpa only [J, Finset.coe_insert] using h
  obtain ⟨ea,fb,v⟩ := cornerTower J (criticalParameter roots) inc (a := a) (b := b) (e := e) (f := f)
    empty (fun s i hi => quotientParameter_regular roots (s := (s : Set ι)) (i := i) hi) ker ha hb he hf
    (parameterHomotopy roots hroot a ha) (parameterHomotopy roots hroot b hb) ne nf hv Finset.univ
  let ρ := Ideal.Quotient.mk (J Finset.univ)
  have hj : J Finset.univ = criticalPointIdeal roots := by simpa [J] using parameterIdeal_univ roots
  let inst : (J Finset.univ).IsMaximal := hj ▸ criticalPointIdeal_isMaximal roots
  let := Ideal.Quotient.field (J Finset.univ)
  have hw : ρ W = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [hj, criticalPointIdeal_eq_ker, RingHom.mem_ker]; exact evaluation_potential roots hroot)
  have square {l : ℕ} (d : Mat l l S) (hd : d*d=W • 1) : d.map ρ * d.map ρ = 0 := by
    rw [← Matrix.map_mul, hd, map_smul_matrix ρ W (1 : Mat l l S), hw, zero_smul]
  exact residueCorner (square a ha) (square b hb) (projection_map ρ he).1 (projection_map ρ hf).1 ea fb v

end JainFirst.LaurentCorners
