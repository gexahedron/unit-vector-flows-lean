module

public import JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.Floer.V4.Cards.GeneratorsFlow
public import JainFirst.TiltedTorusProducts
import all JainFirst.Floer.V4.PairExistence.RoundGraphHeightPairs
import all JainFirst.TiltedTorusLocal

/-!
# The selected universal torus self pair has exactly `2 ^ card (Dart E)` chords

For the selected height pair `V4.roundGraphHeightPairData G φ none none` the time-one
chord flow is a product of sphere rotations. A chord is determined by its initial point,
which lies on the Clifford torus and is carried into it. On each factor this is the
intersection of the equator with a rotated equator: either the whole equator, which the
finiteness of the selected chords excludes, or exactly two antipodal points.

This is the positive control for the chord-rank test of the old C06 normalization
(`card_universalGenerators_of_normalization`): the selected pair has the minimal rank.
It is not a statement about strip counts.
-/

public noncomputable section

open Function Matrix Metric Set TauCeti WithLp
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus

namespace JainFirst.Unconditional.Torus

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The equator of the round two-sphere. -/
def sphereEquator : Set UnitSphere := {p | (p : Vec3) 2 = 0}

/-- Points of the equator carried into the equator by a rotation. -/
def equatorPair (g : SO₃) : Set UnitSphere :=
  sphereEquator ∩ sphereRotation g ⁻¹' sphereEquator

theorem mem_equatorPair_iff (g : SO₃) (p : UnitSphere) :
    p ∈ equatorPair g ↔ (p : Vec3) 2 = 0 ∧
      (g : Matrix (Fin 3) (Fin 3) ℝ) 2 0 * (p : Vec3) 0 +
        (g : Matrix (Fin 3) (Fin 3) ℝ) 2 1 * (p : Vec3) 1 = 0 := by
  have h := congrFun (sphereRotation_coordinates g p) 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h
  change (p : Vec3) 2 = 0 ∧ (sphereRotation g p : Vec3) 2 = 0 ↔ _
  change ofLp (sphereRotation g p : Vec3) 2 = _ at h
  constructor
  · rintro ⟨h2, hg⟩
    refine ⟨h2, ?_⟩
    have : ofLp (sphereRotation g p : Vec3) 2 = 0 := hg
    rw [h] at this
    change _ * (p : Vec3) 0 + _ * (p : Vec3) 1 + _ * (p : Vec3) 2 = 0 at this
    rw [h2, mul_zero, add_zero] at this
    exact this
  · rintro ⟨h2, hg⟩
    refine ⟨h2, ?_⟩
    rw [h]
    change _ * (p : Vec3) 0 + _ * (p : Vec3) 1 + _ * (p : Vec3) 2 = 0
    rw [h2, mul_zero, add_zero]
    exact hg

/-- The equator is infinite. -/
theorem sphereEquator_infinite : sphereEquator.Infinite := by
  let f : ℝ → UnitSphere := fun t ↦
    ⟨toLp 2 ![t / Real.sqrt (1 + t ^ 2), 1 / Real.sqrt (1 + t ^ 2), 0], by
      apply mem_sphere_of_coordinates
      have hs : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
      have hp : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
      field_simp
      nlinarith [hs]⟩
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ fun t ↦ ?_
  · intro s t hst
    have h0 := congrArg (fun p : UnitSphere ↦ (p : Vec3) 0) hst
    have h1 := congrArg (fun p : UnitSphere ↦ (p : Vec3) 1) hst
    simp only [f] at h0 h1
    change s / Real.sqrt (1 + s ^ 2) = t / Real.sqrt (1 + t ^ 2) at h0
    change 1 / Real.sqrt (1 + s ^ 2) = 1 / Real.sqrt (1 + t ^ 2) at h1
    have hs : 0 < Real.sqrt (1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
    have ht : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.2 (by positivity)
    have he : Real.sqrt (1 + s ^ 2) = Real.sqrt (1 + t ^ 2) := by
      field_simp at h1
      linarith
    rw [he] at h0
    field_simp at h0
    exact h0
  · change ((f t : UnitSphere) : Vec3) 2 = 0
    rfl

/-- A rotation fixing the equator setwise is excluded by finiteness of its pair. -/
theorem equatorPair_coeffs_ne_zero (g : SO₃) (hfin : (equatorPair g).Finite) :
    (g : Matrix (Fin 3) (Fin 3) ℝ) 2 0 ^ 2 + (g : Matrix (Fin 3) (Fin 3) ℝ) 2 1 ^ 2 ≠ 0 := by
  intro h
  have ha := sq_nonneg ((g : Matrix (Fin 3) (Fin 3) ℝ) 2 0)
  have hb := sq_nonneg ((g : Matrix (Fin 3) (Fin 3) ℝ) 2 1)
  have h0 : (g : Matrix (Fin 3) (Fin 3) ℝ) 2 0 = 0 := by nlinarith
  have h1 : (g : Matrix (Fin 3) (Fin 3) ℝ) 2 1 = 0 := by nlinarith
  apply sphereEquator_infinite
  refine hfin.subset fun p hp ↦ (mem_equatorPair_iff g p).2 ⟨hp, ?_⟩
  rw [h0, h1]
  ring

/-- The sign attached to a Boolean. -/
def boolSign (s : Bool) : ℝ := if s then -1 else 1

theorem boolSign_sq (s : Bool) : boolSign s ^ 2 = 1 := by
  cases s <;> norm_num [boolSign]

theorem boolSign_injective : Function.Injective boolSign := by
  intro s t h
  cases s <;> cases t <;> first | rfl | (norm_num [boolSign] at h)

section Corners

variable (g : SO₃)

local notation "ga" => (g : Matrix (Fin 3) (Fin 3) ℝ) 2 0
local notation "gb" => (g : Matrix (Fin 3) (Fin 3) ℝ) 2 1

/-- The two common points of the equator and a distinct rotated equator. -/
def pairCorner (h : ga ^ 2 + gb ^ 2 ≠ 0) (s : Bool) : UnitSphere :=
  ⟨toLp 2 ![boolSign s * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * (-gb),
    boolSign s * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * ga, 0], by
      apply mem_sphere_of_coordinates
      have hpos : 0 < ga ^ 2 + gb ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
      have hs : Real.sqrt (ga ^ 2 + gb ^ 2) ^ 2 = ga ^ 2 + gb ^ 2 := Real.sq_sqrt hpos.le
      have hq : 0 < Real.sqrt (ga ^ 2 + gb ^ 2) := Real.sqrt_pos.2 hpos
      have hb := boolSign_sq s
      field_simp
      nlinarith [hs, hb]⟩

theorem mem_equatorPair_iff_corner (h : ga ^ 2 + gb ^ 2 ≠ 0) (p : UnitSphere) :
    p ∈ equatorPair g ↔ ∃ s, p = pairCorner g h s := by
  have hpos : 0 < ga ^ 2 + gb ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hs : Real.sqrt (ga ^ 2 + gb ^ 2) ^ 2 = ga ^ 2 + gb ^ 2 := Real.sq_sqrt hpos.le
  have hq : 0 < Real.sqrt (ga ^ 2 + gb ^ 2) := Real.sqrt_pos.2 hpos
  rw [mem_equatorPair_iff]
  constructor
  · rintro ⟨h2, hl⟩
    have hn := sphere_coordinates p
    rw [h2] at hn
    set x := (p : Vec3) 0 with hx
    set y := (p : Vec3) 1 with hy
    set μ := ga * y - gb * x with hμ
    have hμsq : μ ^ 2 = ga ^ 2 + gb ^ 2 := by
      have : μ ^ 2 = (ga ^ 2 + gb ^ 2) * (x ^ 2 + y ^ 2) - (ga * x + gb * y) ^ 2 := by ring
      rw [this, hl]
      nlinarith [hn]
    have hx' : x * (ga ^ 2 + gb ^ 2) = -gb * μ := by
      rw [hμ]; linear_combination ga * hl
    have hy' : y * (ga ^ 2 + gb ^ 2) = ga * μ := by
      rw [hμ]; linear_combination gb * hl
    have hc : ga ^ 2 + gb ^ 2 = Real.sqrt (ga ^ 2 + gb ^ 2) * Real.sqrt (ga ^ 2 + gb ^ 2) :=
      (Real.mul_self_sqrt hpos.le).symm
    have cancel : ∀ u v : ℝ, u * (ga ^ 2 + gb ^ 2) = v * Real.sqrt (ga ^ 2 + gb ^ 2) →
        u * Real.sqrt (ga ^ 2 + gb ^ 2) = v := by
      intro u v huv
      apply mul_right_cancel₀ hq.ne'
      calc u * Real.sqrt (ga ^ 2 + gb ^ 2) * Real.sqrt (ga ^ 2 + gb ^ 2)
          = u * (ga ^ 2 + gb ^ 2) := by rw [mul_assoc, ← hc]
        _ = v * Real.sqrt (ga ^ 2 + gb ^ 2) := huv
    have hdiv : ∀ u : ℝ,
        u = u * Real.sqrt (ga ^ 2 + gb ^ 2) * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ := by
      intro u
      field_simp
    rcases (sq_eq_sq_iff_eq_or_eq_neg).1 (hμsq.trans hs.symm) with hm | hm
    · have hxk := cancel x (-gb) (by rw [hx', hm])
      have hyk := cancel y ga (by rw [hy', hm])
      refine ⟨false, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · change x = boolSign false * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * (-gb)
        rw [hdiv x, hxk]
        norm_num [boolSign, mul_comm]
      · change y = boolSign false * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * ga
        rw [hdiv y, hyk]
        norm_num [boolSign, mul_comm]
      · exact h2
    · have hxk := cancel x gb (by rw [hx', hm]; ring)
      have hyk := cancel y (-ga) (by rw [hy', hm]; ring)
      refine ⟨true, Subtype.ext ?_⟩
      ext i
      fin_cases i
      · change x = boolSign true * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * (-gb)
        rw [hdiv x, hxk]
        norm_num [boolSign, mul_comm]
      · change y = boolSign true * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * ga
        rw [hdiv y, hyk]
        norm_num [boolSign, mul_comm]
      · exact h2
  · rintro ⟨s, rfl⟩
    refine ⟨rfl, ?_⟩
    change ga * (boolSign s * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * (-gb)) +
      gb * (boolSign s * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * ga) = 0
    ring

theorem pairCorner_injective (h : ga ^ 2 + gb ^ 2 ≠ 0) : Function.Injective (pairCorner g h) := by
  intro s t hst
  have hpos : 0 < ga ^ 2 + gb ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hq : (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
  have h0 := congrArg (fun p : UnitSphere ↦ (p : Vec3) 0) hst
  have h1 := congrArg (fun p : UnitSphere ↦ (p : Vec3) 1) hst
  change boolSign s * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * (-gb) =
    boolSign t * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * (-gb) at h0
  change boolSign s * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * ga =
    boolSign t * (Real.sqrt (ga ^ 2 + gb ^ 2))⁻¹ * ga at h1
  apply boolSign_injective
  by_cases ha : ga = 0
  · have hb : gb ≠ 0 := by
      intro hb
      apply h
      rw [ha, hb]
      ring
    exact mul_right_cancel₀ hq (mul_right_cancel₀ (neg_ne_zero.mpr hb) h0)
  · exact mul_right_cancel₀ hq (mul_right_cancel₀ ha h1)

/-- The two corners exhaust the pair. -/
def pairCornerEquiv (h : ga ^ 2 + gb ^ 2 ≠ 0) : Bool ≃ equatorPair g :=
  Equiv.ofBijective (fun s ↦ ⟨pairCorner g h s, (mem_equatorPair_iff_corner g h _).2 ⟨s, rfl⟩⟩)
    ⟨fun s t hst ↦ pairCorner_injective g h (congrArg Subtype.val hst), fun p ↦ by
      obtain ⟨s, hs⟩ := (mem_equatorPair_iff_corner g h p.val).1 p.property
      exact ⟨s, Subtype.ext hs.symm⟩⟩

/-- A finite equator pair has exactly two points. -/
theorem card_equatorPair (hfin : (equatorPair g).Finite) : Nat.card (equatorPair g) = 2 :=
  (Nat.card_congr (pairCornerEquiv g (equatorPair_coeffs_ne_zero g hfin)).symm).trans (by simp)

/-- The equator and any rotated equator meet. -/
theorem equatorPair_nonempty : (equatorPair g).Nonempty := by
  by_cases h : ga ^ 2 + gb ^ 2 = 0
  · have ha := sq_nonneg ga
    have hb := sq_nonneg gb
    have h0 : ga = 0 := by nlinarith
    refine ⟨⟨toLp 2 ![1, 0, 0], mem_sphere_of_coordinates 1 0 0 (by norm_num)⟩, ?_⟩
    rw [mem_equatorPair_iff]
    refine ⟨rfl, ?_⟩
    change ga * 1 + gb * 0 = 0
    rw [h0]
    ring
  · exact ⟨pairCorner g h false, (mem_equatorPair_iff_corner g h _).2 ⟨false, rfl⟩⟩

end Corners

section Chords

variable {ι : Type} [Fintype ι]

/-- For a height Hamiltonian the time-one endpoint equation on the Clifford torus is the
product of the factorwise equator equations. -/
theorem chordInitialPoints_cliffordTorus_of_height
    (B : StripData (sphereProductForm ι)) (a : ι → Vec3)
    (hB : chordVectorField B = fun _ ↦
      (sphereProductForm ι).hamiltonianVectorField (sphereProductHeight a)) :
    chordInitialPoints B (cliffordTorus ι) (cliffordTorus ι) =
      productSet (fun _ : ι ↦ sphereEquator) ∩
        productSet (fun d ↦ sphereRotation (sphereHeightRotation (a d) (1 - 0)) ⁻¹'
          sphereEquator) := by
  have hflow := chordFlow_eq_productRotation_of_height B a hB 0 1
  ext p
  simp only [chordInitialPoints, hflow]
  rfl

/-- A height Hamiltonian with finitely many torus self chords has exactly
`2 ^ card ι` of them. -/
theorem card_cliffordTorus_chords_of_height
    (B : StripData (sphereProductForm ι)) (a : ι → Vec3)
    (hB : chordVectorField B = fun _ ↦
      (sphereProductForm ι).hamiltonianVectorField (sphereProductHeight a))
    [hfin : Finite (HamiltonianChord B (cliffordTorus ι) (cliffordTorus ι))] :
    Nat.card (HamiltonianChord B (cliffordTorus ι) (cliffordTorus ι)) = 2 ^ Fintype.card ι := by
  let hform := (sphereProductForm_isSymplectic ι).isNondegenerate
  let e := chordInitialEquiv B hform (L₀ := cliffordTorus ι) (L₁ := cliffordTorus ι)
  let g : ι → SO₃ := fun d ↦ sphereHeightRotation (a d) (1 - 0)
  have hset := chordInitialPoints_cliffordTorus_of_height B a hB
  rw [Nat.card_congr e, hset]
  have hP : Finite (∀ d, (sphereEquator ∩ sphereRotation (g d) ⁻¹' sphereEquator :
      Set UnitSphere)) := by
    have : Finite (chordInitialPoints B (cliffordTorus ι) (cliffordTorus ι)) :=
      Finite.of_equiv _ e
    rw [hset] at this
    exact Finite.of_equiv _ (productIntersectionEquiv _ _)
  have hne : ∀ d, Nonempty (sphereEquator ∩ sphereRotation (g d) ⁻¹' sphereEquator :
      Set UnitSphere) := fun d ↦ (equatorPair_nonempty (g d)).to_subtype
  refine card_product_inter _ _ 2 fun d ↦ card_equatorPair (g d) ?_
  exact Set.finite_coe_iff.mp (@Finite.of_surjective _ _ hP (Function.eval d)
    (@Function.surjective_eval _ _ hne d))

end Chords

section Selected

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

set_option allowUnsafeReducibility true in
attribute [local reducible] V2.decoration V2.graphLabels

/-- The selected universal torus self pair has exactly `2 ^ card (Dart E)` chords. -/
theorem card_roundGraphHeight_torusChords :
    Nat.card (HamiltonianChord (roundGraphHeightPairData G φ none none)
      (V2.decoratedLabels G none) (V2.decoratedLabels G none)) = 2 ^ Fintype.card (Dart E) := by
  have hfin : Finite (HamiltonianChord (roundGraphHeightPairData G φ none none)
      (V2.decoratedLabels G none) (V2.decoratedLabels G none)) :=
    @Finite.of_fintype _ (roundGraphHeightPairGenerators G φ none none)
  exact @card_cliffordTorus_chords_of_height _ _ _ (roundGraphHeightAxes G φ none none)
    (roundGraphHeightPairData_vectorField G φ none none) hfin

/-- The same count for the recorded finite generator basis of the selected pair. -/
theorem fintype_card_roundGraphHeight_torusChords :
    @Fintype.card _ (roundGraphHeightPairGenerators G φ none none) = 2 ^ Fintype.card (Dart E) := by
  rw [@Fintype.card_eq_nat_card _ (roundGraphHeightPairGenerators G φ none none)]
  exact card_roundGraphHeight_torusChords G φ

/-- Any geometry whose universal torus self pair carries the selected height Hamiltonian
passes the chord-rank test of the old C06 normalization. -/
theorem card_universalGenerators_of_selectedHamiltonian
    (D : FloerGeometry (form := sphereProductForm (Dart E)) (V2.decoratedLabels G))
    [∀ X Y, Fintype (D.Generators X Y)]
    (hH : (D.pairData none none).hamiltonian =
      (roundGraphHeightPairData G φ none none).hamiltonian) :
    Fintype.card (D.Generators none none) = 2 ^ Fintype.card (Dart E) := by
  have hB : chordVectorField (D.pairData none none) = fun _ ↦
      (sphereProductForm (Dart E)).hamiltonianVectorField
        (sphereProductHeight (roundGraphHeightAxes G φ none none)) := by
    rw [← roundGraphHeightPairData_vectorField G φ none none]
    funext t p
    simp only [chordVectorField, hH]
  have hfin : Finite (D.Generators none none) := inferInstance
  rw [Fintype.card_eq_nat_card]
  exact @card_cliffordTorus_chords_of_height _ _ (D.pairData none none)
    (roundGraphHeightAxes G φ none none) hB hfin

end Selected

end JainFirst.Unconditional.Torus
