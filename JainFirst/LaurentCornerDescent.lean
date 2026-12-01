module

public import JainFirst.LaurentMatrixCorners

/-! # Reduction of homotopy idempotents and their mixed corners -/

@[expose] public noncomputable section
namespace JainFirst.LaurentCorners
open Matrix
open scoped Classical

variable {R : Type} [CommRing R] [CharP R 2]
variable {m n o : ℕ}

omit [CharP R 2] in
def dLinear (b : Mat n n R) (a : Mat m m R) : Module.End R (Mat n m R) where
  toFun := differential b a
  map_add' := differential_add b a
  map_smul' := differential_smul b a

/-- Two closed representatives give the same total class when their difference is a boundary. -/
abbrev Homologous (b : Mat n n R) (a : Mat m m R) (x y : Mat n m R) :=
  x - y ∈ LinearMap.range (dLinear b a)

omit [CharP R 2] in
theorem homologous_trans {b : Mat n n R} {a : Mat m m R} {x y z : Mat n m R}
    (h : Homologous b a x y) (k : Homologous b a y z) : Homologous b a x z := by
  simpa only [sub_add_sub_cancel] using (LinearMap.range (dLinear b a)).add_mem h k

omit [CharP R 2] in
theorem homologous_symm {b : Mat n n R} {a : Mat m m R} {x y : Mat n m R}
    (h : Homologous b a x y) : Homologous b a y x := by
  simpa only [neg_sub] using (LinearMap.range (dLinear b a)).neg_mem h

theorem homologous_mul {c : Mat o o R} {b : Mat n n R} {a : Mat m m R}
    {y y' : Mat o n R} {x x' : Mat n m R} (hy : Homologous c b y y') (hx : Homologous b a x x')
    (cy : Closed c b y') (cx : Closed b a x) : Homologous c a (y*x) (y'*x') := by
  have h₁ := boundary_mul_closed (show Boundary c b (y-y') from hy) cx
  have h₂ := closed_mul_boundary cy (show Boundary b a (x-x') from hx)
  convert (LinearMap.range (dLinear c a)).add_mem h₁ h₂ using 1
  simp [Matrix.sub_mul, Matrix.mul_sub]

omit [CharP R 2] in
theorem boundary_of_homologous {b : Mat n n R} {a : Mat m m R} {x y : Mat n m R}
    (h : Homologous b a x y) (hy : Boundary b a y) : Boundary b a x := by
  change x ∈ LinearMap.range (dLinear b a)
  simpa only [sub_add_cancel] using (LinearMap.range (dLinear b a)).add_mem h hy

omit [CharP R 2] in
private theorem homologous_refl (b : Mat n n R) (a : Mat m m R) (x : Mat n m R) :
    Homologous b a x x := by simp [Homologous]

theorem corner_idempotent {b f : Mat n n R} {a e : Mat m m R}
    (he : Projection a e) (hf : Projection b f) {x : Mat n m R} (hx : Closed b a x) :
    Homologous b a (f*(f*x*e)*e) (f*x*e) := by
  have h₁ := homologous_mul (show Homologous b b (f*f) f from hf.2)
    (homologous_refl b a x) hf.1 hx
  have h₂ := homologous_mul h₁ (show Homologous a a (e*e) e from he.2)
    (closed_mul hf.1 hx) (closed_mul he.1 he.1)
  simpa only [Matrix.mul_assoc] using h₂

variable {R' : Type} [CommRing R'] [CharP R' 2] (ρ : R →+* R')

omit [CharP R 2] [CharP R' 2] in
theorem mapD (b : Mat n n R) (a : Mat m m R) (x : Mat n m R) :
    (differential b a x).map ρ = differential (b.map ρ) (a.map ρ) (x.map ρ) := by
  ext i j
  simp [differential, Matrix.mul_apply, map_sum]

omit [CharP R 2] [CharP R' 2] in
theorem mapSurj (hρ : Function.Surjective ρ) (x : Mat n m R') :
    ∃ z : Mat n m R, z.map ρ = x :=
  ⟨fun i j => (hρ (x i j)).choose, Matrix.ext fun i j => (hρ (x i j)).choose_spec⟩

omit [CharP R 2] [CharP R' 2] in
private theorem mapKer (t : R) (hk : ∀ x, ρ x = 0 ↔ ∃ y, x = t*y) (x : Mat n m R)
    (h : x.map ρ = 0) : ∃ y, x = t • y := by
  have h' i j := (hk (x i j)).mp (congrFun (congrFun h i) j)
  exact ⟨fun i j => (h' i j).choose, Matrix.ext fun i j => (h' i j).choose_spec⟩

omit [CharP R 2] in
private theorem matRegular (t : R) (ht : Function.Injective (t * ·)) :
    Function.Injective (fun x : Mat n m R => t • x) :=
  fun _ _ h => Matrix.ext fun i j => ht (congrFun (congrFun h i) j)

omit [CharP R 2] [CharP R' 2] in
private theorem map_sub_matrix (x y : Mat n m R) :
    (x-y).map ρ = x.map ρ - y.map ρ := by ext; simp

omit [CharP R 2] [CharP R' 2] in
theorem projection_map {a e : Mat m m R} (he : Projection a e) : Projection (a.map ρ) (e.map ρ) := by
  obtain ⟨ce, h, hh⟩ := he
  refine ⟨?_, h.map ρ, ?_⟩
  · rw [Closed, ← mapD, ce]; ext; simp
  · rw [← mapD, hh, map_sub_matrix, Matrix.map_mul]

omit [CharP R' 2] in
/-- A projection that dies after reduction is divisible by the parameter in cohomology. -/
theorem projection_scalar_factor {a e : Mat m m R} {w t : R} (ha : a*a = w • 1)
    (he : Projection a e) (reg : Function.Injective (t * ·)) (surj : Function.Surjective ρ)
    (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = t*y) :
    Boundary (a.map ρ) (a.map ρ) (e.map ρ) →
      ∃ u, Closed a a u ∧ Homologous a a e (t • u) := by
  intro ⟨h, h₀⟩
  obtain ⟨v, rfl⟩ := mapSurj ρ surj h
  have hz : (e - differential a a v).map ρ = 0 := by rw [map_sub_matrix, mapD, h₀, sub_self]
  obtain ⟨u, hu⟩ := mapKer ρ t ker _ hz
  have du : Closed a a u := by
    apply matRegular t reg
    dsimp only
    rw [← differential_smul, ← hu]
    change dLinear a a (e - differential a a v) = t • 0
    rw [map_sub, smul_zero]
    change differential a a e - differential a a (differential a a v) = 0
    rw [he.1, differential_sq ha ha, sub_self]
  exact ⟨u, du, v, by change differential a a v = e - t • u; rw [← hu]; abel⟩

omit [CharP R' 2] in
/-- A nonzero homotopy idempotent survives a regular reduction if the square of
the parameter is nullhomotopic. -/
theorem projection_survives {a e k : Mat m m R} {w t : R} (ha : a*a = w • 1)
    (he : Projection a e) (hh : differential a a k = t^2 • 1)
    (reg : Function.Injective (t * ·)) (surj : Function.Surjective ρ)
    (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = t*y) (hne : ¬ Boundary a a e) :
    ¬ Boundary (a.map ρ) (a.map ρ) (e.map ρ) := by
  intro h
  obtain ⟨u, du, het⟩ := projection_scalar_factor ρ ha he reg surj ker h
  have he2 := homologous_mul het het (show Closed a a (t • u) by
    rw [Closed, differential_smul, du, smul_zero]) he.1
  apply hne
  apply boundary_of_homologous (homologous_trans (homologous_symm he.2) he2)
  refine ⟨k*(u*u), ?_⟩
  rw [differential_mul a a a, hh, closed_mul du du, Matrix.mul_zero, add_zero,
    Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

/-- Vanishing of a mixed projection descends even when reduced cycles have no closed lift. -/
theorem vanishingCorner_map {a e : Mat m m R} {b f : Mat n n R} {w t : R}
    (ha : a*a = w • 1) (hb : b*b = w • 1) (he : Projection a e) (hf : Projection b f)
    (reg : Function.Injective (t * ·)) (surj : Function.Surjective ρ)
    (ker : ∀ x, ρ x = 0 ↔ ∃ y, x = t*y) (h : VanishingCorner (a := a) (b := b) e f) :
    VanishingCorner (a := a.map ρ) (b := b.map ρ) (e.map ρ) (f.map ρ) := by
  intro z cz
  obtain ⟨x, rfl⟩ := mapSurj ρ surj z
  have hz : (differential b a x).map ρ = 0 := (mapD ρ b a x).trans cz
  obtain ⟨u, hu⟩ := mapKer ρ t ker _ hz
  have cu : Closed b a u := by
    apply matRegular t reg
    dsimp only
    rw [← differential_smul, ← hu, differential_sq hb ha, smul_zero]
  obtain ⟨v, hv⟩ := h u cu
  have chain (c : Mat n m R) : differential b a (f*c*e) = f*differential b a c*e := by
    simp [differential_mul b a a, differential_mul b b a, he.1, hf.1]
  have cy : Closed b a (f*x*e - t • v) := by
    change dLinear b a (_ - _) = 0
    rw [map_sub]
    change differential b a (f*x*e) - differential b a (t • v) = 0
    rw [chain, differential_smul, hv, hu, Matrix.mul_smul, Matrix.smul_mul, sub_self]
  obtain ⟨y, hy⟩ := h _ cy
  have ht : ρ t = 0 := (ker t).mpr ⟨1, (mul_one t).symm⟩
  have ht0 : (t • v).map ρ = 0 := by ext; simp [ht]
  apply boundary_of_homologous (homologous_symm
    (corner_idempotent (projection_map ρ he) (projection_map ρ hf) cz))
  refine ⟨y.map ρ, ?_⟩
  rw [← mapD, hy, Matrix.map_mul, Matrix.map_mul, map_sub_matrix, ht0, sub_zero,
    Matrix.map_mul, Matrix.map_mul]

omit [CharP R 2] [CharP R' 2] in
theorem map_smul_matrix (t : R) (x : Mat n m R) :
    (t • x).map ρ = ρ t • x.map ρ := by ext; simp

omit [CharP R 2] [CharP R' 2] in
theorem mapBoundary {b : Mat n n R} {a : Mat m m R} {x : Mat n m R} (h : Boundary b a x) :
    Boundary (b.map ρ) (a.map ρ) (x.map ρ) := by
  obtain ⟨v,rfl⟩ := h
  exact ⟨v.map ρ, (mapD ρ b a v).symm⟩

omit [CharP R 2] [CharP R' 2] in
theorem reflectBoundary (bij : Function.Bijective ρ) {b : Mat n n R} {a : Mat m m R}
    {x : Mat n m R} (h : Boundary (b.map ρ) (a.map ρ) (x.map ρ)) : Boundary b a x := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨v,rfl⟩ := mapSurj ρ bij.2 z
  exact ⟨v, Matrix.ext fun i j => bij.1 (congrFun (congrFun ((mapD ρ b a v).trans hz) i) j)⟩

omit [CharP R 2] [CharP R' 2] in
theorem vanishingCorner_iso (bij : Function.Bijective ρ) {a e : Mat m m R} {b f : Mat n n R}
    (h : VanishingCorner (a := a) (b := b) e f) :
    VanishingCorner (a := a.map ρ) (b := b.map ρ) (e.map ρ) (f.map ρ) := by
  intro z hz
  obtain ⟨x,rfl⟩ := mapSurj ρ bij.2 z
  have hx : Closed b a x := Matrix.ext fun i j => bij.1
    ((congrFun (congrFun ((mapD ρ b a x).trans hz) i) j).trans (map_zero ρ).symm)
  simpa only [Matrix.map_mul] using mapBoundary ρ (h x hx)

end JainFirst.LaurentCorners
