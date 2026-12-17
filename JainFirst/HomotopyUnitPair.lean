module

public import TauCeti.Algebra.Homology.Contraction.Linear.Basic
public import TauCeti.Algebra.Homology.SquareZero
public import TauCeti.Algebra.Module.GradedModule.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# The split complex underlying a homotopy-unit extension

For a differential module `M` and a closed linear map `e : S → M`, adjoining two
copies of `S` gives the complex with differential
`D(x,a,b) = (d(x) - e(b), b, 0)`. Thus `D(f(b)) = e⁺(b) - i(e(b))`.
The projection `p(x,a,b) = x + e(a)` and `h(x,a,b) = (0,0,a)` give an explicit
special contraction onto `M`. In particular the projection induces an isomorphism
on cohomology, including when the chosen old unit is zero or a boundary.

These are differential-module constructions. Higher operations and A∞ functor
equations are separate from the split contraction.
-/

public noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.HomotopyUnitPair

universe w v s

variable {R : Type w} [CommRing R] {M : Type v} {S : Type s}
  [AddCommGroup M] [Module R M] [AddCommGroup S] [Module R S]

/-- The old module with a formal unit summand and a homotopy summand. -/
abbrev Carrier (M : Type v) (S : Type s) := M × S × S

/-- Inclusion of the old cochains. -/
def inclusion : M →ₗ[R] Carrier M S := LinearMap.inl R M (S × S)

/-- Inclusion of the formal strict-unit summand. -/
def unitInclusion : S →ₗ[R] Carrier M S :=
  (LinearMap.inr R M (S × S)) ∘ₗ LinearMap.inl R S S

/-- Inclusion of the homotopy summand. -/
def homotopyInclusion : S →ₗ[R] Carrier M S :=
  (LinearMap.inr R M (S × S)) ∘ₗ LinearMap.inr R S S

/-- The extended unary operation, with `D f = e⁺ - e`. -/
def differential (d : Module.End R M) (e : S →ₗ[R] M) :
    Module.End R (Carrier M S) where
  toFun x := (d x.1 - e x.2.2, x.2.2, 0)
  map_add' x y := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel
    · simp
  map_smul' r x := by simp [smul_sub]

/-- Projection replacing the formal unit by the chosen old cochain. -/
def projection (e : S →ₗ[R] M) : Carrier M S →ₗ[R] M where
  toFun x := x.1 + e x.2.1
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r x := by simp [smul_add]

/-- The contracting homotopy sends the formal unit to its homotopy generator. -/
def homotopy : Module.End R (Carrier M S) where
  toFun x := (0, 0, x.2.1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

variable (d : Module.End R M) (e : S →ₗ[R] M) (he : d ∘ₗ e = 0)

include he in
private theorem closed (a : S) : d (e a) = 0 := LinearMap.congr_fun he a

include he in
/-- The extended unary operation squares to zero whenever the old one does. -/
theorem differential_sq (hd : d ∘ₗ d = 0) :
    differential d e ∘ₗ differential d e = 0 := by
  apply LinearMap.ext
  intro x
  apply Prod.ext
  · change d (d x.1 - e x.2.2) - e 0 = 0
    rw [map_sub, closed d e he]
    have hdx : d (d x.1) = 0 := LinearMap.congr_fun hd x.1
    simp [hdx]
  · rfl

/-- The unary operation on the homotopy generator is the formal unit minus the old unit. -/
theorem differential_homotopyInclusion (a : S) :
    differential d e (homotopyInclusion (R := R) a) =
      unitInclusion (R := R) a - inclusion (R := R) (e a) := by
  simp [differential, homotopyInclusion, unitInclusion, inclusion]

/-- The formal unit is closed. -/
theorem differential_unitInclusion (a : S) :
    differential d e (unitInclusion (R := R) a) = 0 := by
  simp [differential, unitInclusion]

/-- The explicit strong deformation retract of the extended complex onto the old complex. -/
def contraction : TauCeti.LinearSpecialContraction (differential d e) d where
  incl := inclusion
  proj := projection e
  homotopy := homotopy
  dM_comp_incl := by apply LinearMap.ext; intro x; simp [differential, inclusion]
  proj_comp_dM := by
    apply LinearMap.ext
    intro x
    simp [differential, projection, closed d e he]
  proj_comp_incl := by apply LinearMap.ext; intro x; simp [projection, inclusion]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · change d 0 - e x.2.1 + 0 = x.1 - (x.1 + e x.2.1)
      rw [map_zero]
      abel
    · change (x.2.1, 0) + (0, x.2.2) = x.2 - (0, 0)
      apply Prod.ext
      · change x.2.1 + 0 = x.2.1 - 0
        simp
      · change 0 + x.2.2 = x.2.2 - 0
        simp
  homotopy_comp_incl := by apply LinearMap.ext; intro x; simp [homotopy, inclusion]
  proj_comp_homotopy := by apply LinearMap.ext; intro x; simp [projection, homotopy]
  homotopy_comp_homotopy := by apply LinearMap.ext; intro x; simp [homotopy]

include he in
/-- The projection to the old complex is a chain map. -/
theorem projection_chain :
    projection e ∘ₗ differential d e = d ∘ₗ projection e :=
  (contraction d e he).proj_comp_dM

/-- The projection on cohomology induced by replacing the formal unit by the old unit. -/
def cohomologyProjection (hd : d ∘ₗ d = 0) :
    (differential d e).homology (differential_sq d e he hd) →ₗ[R] d.homology hd :=
  LinearMap.homologyMap (projection e) (differential_sq d e he hd) hd
    (projection_chain d e he)

/-- The projection induces a bijection on total cohomology. -/
theorem cohomologyProjection_bijective (hd : d ∘ₗ d = 0) :
    Function.Bijective (cohomologyProjection d e he hd) := by
  let c := contraction d e he
  constructor
  · apply (LinearMap.homologyMap_injective_iff _ _ _ _).mpr
    intro z hz hpz
    obtain ⟨y, hy⟩ := hpz
    refine ⟨c.incl y + c.homotopy z, ?_⟩
    have hc := c.incl_proj_apply z
    rw [LinearMap.mem_ker.mp hz, map_zero, sub_zero] at hc
    calc
      differential d e (c.incl y + c.homotopy z) =
          c.incl (d y) + differential d e (c.homotopy z) := by
        rw [map_add, c.dM_incl_apply]
      _ = c.incl (c.proj z) + differential d e (c.homotopy z) := by
        change d y = c.proj z at hy
        rw [hy]
      _ = z := by rw [hc, sub_add_cancel]
  · apply (LinearMap.homologyMap_surjective_iff _ _ _ _).mpr
    intro y hy
    refine ⟨c.incl y, ?_, ?_⟩
    · rw [LinearMap.mem_ker, c.dM_incl_apply, LinearMap.mem_ker.mp hy, map_zero]
    · change y - c.proj (c.incl y) ∈ LinearMap.range d
      rw [c.proj_incl_apply, sub_self]
      exact Submodule.zero_mem _

/-- The cohomology isomorphism supplied by the explicit unit-pair contraction. -/
def cohomologyEquiv (hd : d ∘ₗ d = 0) :
    (differential d e).homology (differential_sq d e he hd) ≃ₗ[R] d.homology hd :=
  LinearEquiv.ofBijective (cohomologyProjection d e he hd)
    (cohomologyProjection_bijective d e he hd)

/-- Adding a finite-dimensional unit pair preserves finite-dimensionality. -/
instance finite [Module.Finite R M] [Module.Finite R S] :
    Module.Finite R (Carrier M S) := inferInstanceAs (Module.Finite R (M × S × S))

private theorem all_parities : (Set.univ : Set (ZMod 2)) = {0, 1} := by
  ext p
  fin_cases p <;> simp

/-- A module concentrated in one specified parity. -/
def concentrated (p : ZMod 2) : TauCeti.InternalGrading R S (ZMod 2) where
  piece q := if q = p then ⊤ else ⊥
  isInternal := by
    apply (DirectSum.isInternal_submodule_iff_isCompl _ (by decide : (0 : ZMod 2) ≠ 1)
      all_parities).mpr
    fin_cases p
    · simpa using (isCompl_top_bot : IsCompl (⊤ : Submodule R S) ⊥)
    · simpa using (isCompl_bot_top : IsCompl (⊥ : Submodule R S) ⊤)

/-- Membership in a concentrated parity piece. -/
theorem mem_concentrated_iff (p q : ZMod 2) (a : S) :
    a ∈ (concentrated (R := R) (S := S) p).piece q ↔ q = p ∨ a = 0 := by
  by_cases h : q = p <;> simp [concentrated, h]

/-- The extension grading: formal units are even and homotopy generators are odd. -/
def grading (G : TauCeti.InternalGrading R M (ZMod 2)) :
    TauCeti.InternalGrading R (Carrier M S) (ZMod 2) :=
  G.prod ((concentrated 0).prod (concentrated 1))

/-- The parity of a cochain is tested on the old component and the two new coefficients. -/
theorem mem_grading_iff (G : TauCeti.InternalGrading R M (ZMod 2))
    (p : ZMod 2) (x : Carrier M S) :
    x ∈ (grading G).piece p ↔
      x.1 ∈ G.piece p ∧ (p = 0 ∨ x.2.1 = 0) ∧ (p = 1 ∨ x.2.2 = 0) := by
  simp only [grading, TauCeti.InternalGrading.prod_piece, Submodule.mem_prod,
    mem_concentrated_iff]

/-- The old cochains retain their parity under inclusion. -/
theorem inclusion_mem_grade (G : TauCeti.InternalGrading R M (ZMod 2))
    {p : ZMod 2} {x : M} (hx : x ∈ G.piece p) :
    inclusion (R := R) (S := S) x ∈ (grading G).piece p := by
  exact (mem_grading_iff G p _).mpr ⟨hx, Or.inr rfl, Or.inr rfl⟩

/-- The formal strict-unit summand has parity zero. -/
theorem unitInclusion_mem_grade (G : TauCeti.InternalGrading R M (ZMod 2)) (a : S) :
    unitInclusion (R := R) a ∈ (grading G).piece 0 :=
  (mem_grading_iff G 0 _).mpr ⟨Submodule.zero_mem _, Or.inl rfl, Or.inr rfl⟩

/-- The homotopy summand has parity one, which is degree minus one in the parity grading. -/
theorem homotopyInclusion_mem_grade (G : TauCeti.InternalGrading R M (ZMod 2)) (a : S) :
    homotopyInclusion (R := R) a ∈ (grading G).piece 1 :=
  (mem_grading_iff G 1 _).mpr ⟨Submodule.zero_mem _, Or.inr rfl, Or.inl rfl⟩

/-- If the old unary operation is odd and the old units are even, the extended unary
operation is odd. -/
theorem differential_mem_grade (G : TauCeti.InternalGrading R M (ZMod 2))
    (hdg : ∀ (p : ZMod 2) (x : M), x ∈ G.piece p → d x ∈ G.piece (p + 1))
    (heg : ∀ a, e a ∈ G.piece 0) {p : ZMod 2} {x : Carrier M S}
    (hx : x ∈ (grading G).piece p) :
    differential d e x ∈ (grading G).piece (p + 1) := by
  classical
  obtain ⟨hx, ha, hb⟩ := (mem_grading_iff G p x).mp hx
  rw [mem_grading_iff]
  fin_cases p
  · have hb : x.2.2 = 0 := hb.resolve_left (by exact zero_ne_one)
    refine ⟨?_, Or.inr hb, Or.inr rfl⟩
    simpa [differential, hb] using hdg 0 x.1 hx
  · refine ⟨?_, Or.inl (by rfl), Or.inr rfl⟩
    change d x.1 - e x.2.2 ∈ G.piece (1 + 1)
    have he' : e x.2.2 ∈ G.piece ((1 : ZMod 2) + 1) := by
      rw [show (1 : ZMod 2) + 1 = 0 by decide]
      exact heg x.2.2
    exact Submodule.sub_mem _ (hdg 1 x.1 hx) he'

/-- Replacing the formal unit by the old even unit preserves parity. -/
theorem projection_mem_grade (G : TauCeti.InternalGrading R M (ZMod 2))
    (heg : ∀ a, e a ∈ G.piece 0) {p : ZMod 2} {x : Carrier M S}
    (hx : x ∈ (grading G).piece p) : projection e x ∈ G.piece p := by
  obtain ⟨hx, ha, hb⟩ := (mem_grading_iff G p x).mp hx
  rcases ha with rfl | ha
  · exact Submodule.add_mem _ hx (heg x.2.1)
  · simpa [projection, ha] using hx

/-- The contracting homotopy has odd parity. -/
theorem homotopy_mem_grade (G : TauCeti.InternalGrading R M (ZMod 2))
    {p : ZMod 2} {x : Carrier M S} (hx : x ∈ (grading G).piece p) :
    homotopy (R := R) x ∈ (grading G).piece (p + 1) := by
  obtain ⟨hx, ha, hb⟩ := (mem_grading_iff G p x).mp hx
  rw [mem_grading_iff]
  refine ⟨Submodule.zero_mem _, Or.inr rfl, ?_⟩
  rcases ha with rfl | ha
  · exact Or.inl (by decide)
  · exact Or.inr ha

end JainFirst.HomotopyUnitPair
