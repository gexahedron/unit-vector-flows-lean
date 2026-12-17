module

public import JainFirst.Pairwise.NativeCylindricalTrace
public import JainFirst.Pairwise.PlaneHandleCylinders

/-! The three literal horizontal cylindrical ends of the completed native lift. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

local notation "B" => (heightDomain × Circle)
local notation "N" => (UnitSphere × UnitSphere)
local notation "ν" => horizontalTraceRotation

/-- Lift a reduced curve with its entire native circle fibre. -/
def nativeArcLift (S : Set B) : Set N :=
  nativeCircleBundle '' (S ×ˢ univ)

/-- The two product caps, expressed with their full sphere parameters. -/
def nativePolarEndCaps : Set N :=
  polarAntidiagonal '' {b : UnitSphere | 1 / 2 < |(b : Vec3) 2|}

/-- The completed outgoing surgery fibre, including both poles. -/
def nativeSmoothedSurgerySphere (R : ℝ) : Set N :=
  nativeArcLift (smoothedSurgeryArc R) ∪ nativePolarEndCaps

theorem mem_nativeArcLift (S : Set B) (p : N) : p ∈ nativeArcLift S ↔
    ∃ b ∈ S, ∃ v : Circle, nativeCircleBundle (b, v) = p := by
  constructor
  · rintro ⟨⟨b, v⟩, ⟨hb, _⟩, he⟩
    exact ⟨b, hb, v, he⟩
  · rintro ⟨b, hb, v, he⟩
    exact ⟨(b, v), ⟨hb, mem_univ _⟩, he⟩

theorem nativeArcLift_equator : nativeArcLift (range surgeryEquator) =
    {p : N | (p.1 : Vec3) 2 = 0 ∧ (p.2 : Vec3) 2 = 0} := by
  ext p
  constructor
  · rintro ⟨⟨b, v⟩, ⟨hb, _⟩, rfl⟩
    exact (lift_equators_iff b v).mpr ((mem_range_surgeryEquator_iff b).mp hb)
  · intro hp
    let a : ZeroLevel := ⟨p, ⟨by rw [hp.1]; norm_num, by rw [hp.1, hp.2]; ring⟩⟩
    obtain ⟨⟨b, v⟩, he⟩ := lift_surjective a
    have hv : nativeCircleBundle (b, v) = p := congrArg Subtype.val he
    refine ⟨(b, v), ⟨?_, mem_univ _⟩, hv⟩
    apply (mem_range_surgeryEquator_iff b).mpr
    apply (lift_equators_iff b v).mp
    change ((nativeCircleBundle (b, v)).1 : Vec3) 2 = 0 ∧
      ((nativeCircleBundle (b, v)).2 : Vec3) 2 = 0
    rw [hv]
    exact hp

theorem nativeArcLift_meridian_caps :
    nativeArcLift (range surgeryMeridian) ∪ nativePolarEndCaps =
      {p : N | p.1 = -p.2} := by
  ext p
  constructor
  · rintro (⟨⟨b, v⟩, ⟨hb, _⟩, rfl⟩ | ⟨b, _, rfl⟩)
    · apply Subtype.ext
      exact (lift_antidiagonal_iff b v).mpr ((mem_range_surgeryMeridian_iff b).mp hb)
    · rfl
  · intro hp
    by_cases hcap : 1 / 2 < |(p.2 : Vec3) 2|
    · exact Or.inr ⟨p.2, hcap, Prod.ext hp.symm rfl⟩
    · have hsmall : |(p.2 : Vec3) 2| ≤ 1 / 2 := le_of_not_gt hcap
      have hfirst : (p.1 : Vec3) 2 = -(p.2 : Vec3) 2 := by rw [hp]; rfl
      let a : ZeroLevel := ⟨p, ⟨⟨by linarith [(abs_le.mp hsmall).2],
        by linarith [(abs_le.mp hsmall).1]⟩, by linarith⟩⟩
      obtain ⟨⟨b, v⟩, he⟩ := lift_surjective a
      have hv : nativeCircleBundle (b, v) = p := congrArg Subtype.val he
      refine Or.inl ⟨(b, v), ⟨?_, mem_univ _⟩, hv⟩
      apply (mem_range_surgeryMeridian_iff b).mpr
      apply (lift_antidiagonal_iff b v).mp
      change ((nativeCircleBundle (b, v)).1 : Vec3) = -((nativeCircleBundle (b, v)).2 : Vec3)
      rw [hv, hp]
      rfl

theorem mem_nonpolarCylindricalTrace {R : ℝ} (hR : 0 < R) (p : ℂ × N) :
    p ∈ nonpolarCylindricalTrace hR ↔
      ∃ b : B, ∃ v : Circle, (p.1, b) ∈ planeHandle hR ∧
        nativeCircleBundle (b, v) = p.2 := by
  constructor
  · rintro ⟨⟨a, v⟩, he⟩
    have hz : a.val.1 = p.1 := congrArg Prod.fst he
    have hs : nativeCircleBundle (a.val.2, v) = p.2 := congrArg Prod.snd he
    exact ⟨a.val.2, v, hz ▸ a.property, hs⟩
  · rintro ⟨b, v, hb, he⟩
    exact ⟨(⟨(p.1, b), hb⟩, v), Prod.ext rfl he⟩

private theorem mem_polarCylindricalTrace {R : ℝ} (p : ℂ × N) :
    p ∈ range (polarArc (horizontalPlanarArc R 1 ν)) ∩
        {a | 1 / 2 < |cylindricalTraceHeight a|} ↔
      p.1 ∈ range (horizontalPlanarArc R 1 ν) ∧ p.2 ∈ nativePolarEndCaps := by
  constructor
  · rintro ⟨⟨⟨q, b⟩, rfl⟩, hb⟩
    change 1 / 2 < |(b : Vec3) 2| at hb
    exact ⟨mem_range_self q, ⟨b, hb, rfl⟩⟩
  · rintro ⟨⟨q, hq⟩, ⟨b, hb, he⟩⟩
    refine ⟨⟨(q, b), Prod.ext hq he⟩, ?_⟩
    have hs : b = p.2.2 := congrArg Prod.snd he
    change 1 / 2 < |(p.2.2 : Vec3) 2|
    change 1 / 2 < |(b : Vec3) 2| at hb
    simpa only [hs] using hb

private def testMeridian : B := surgeryMeridian ⟨3 / 4, by constructor <;> norm_num⟩

private theorem planeHandle_test_meridian {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) (z : ℂ) :
    (z, testMeridian) ∈ planeHandle hR ↔ z ∈ range (horizontalPlanarArc R 1 ν) := by
  rw [mem_planeHandle_iff_polar_product_of_height_large hR hsmall (z, testMeridian)
    (by norm_num [testMeridian, surgeryMeridian])]
  simp [testMeridian, surgeryMeridian]

private theorem testMeridian_mem_smoothed {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) : testMeridian ∈ smoothedSurgeryArc R := by
  let q := -6 * R
  let z := horizontalPlanarArc R 1 ν q
  have hm : (z, testMeridian) ∈ planeHandle hR :=
    (planeHandle_test_meridian hR hsmall z).mpr (mem_range_self q)
  exact ((planeHandle_mem_before hR hsmall (z, testMeridian)
    (horizontalPlanarArc_base R 1 horizontalTraceRotation_ne_zero q)
    (by dsimp [q]; linarith)).mp hm).2

/-- Outside one real strip the completed native trace is exactly the two
incoming product cylinders and the single outgoing surgery cylinder. -/
theorem cylindricalTrace_cylindrical_ends {R : ℝ} (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p : ℂ × N, p.1.re < -C → (p ∈ cylindricalTrace hR ↔
        (p.1.im = 0 ∧ (p.2.1 : Vec3) 2 = 0 ∧ (p.2.2 : Vec3) 2 = 0) ∨
        (p.1.im = 8 * R * horizontalTraceRotation.im ∧ p.2.1 = -p.2.2))) ∧
      (∀ p : ℂ × N, C < p.1.re → (p ∈ cylindricalTrace hR ↔
        p.1.im = -4 * R * horizontalTraceRotation.im ∧ p.2 ∈ nativeSmoothedSurgerySphere R)) := by
  obtain ⟨C, hC, hleft, hright⟩ := planeHandle_cylindrical_ends hR hsmall
  have hΓleft (z : ℂ) (hz : z.re < -C) :
      z ∈ range (horizontalPlanarArc R 1 ν) ↔ z.im = 8 * R * horizontalTraceRotation.im := by
    rw [← planeHandle_test_meridian hR hsmall z, hleft (z, testMeridian) hz]
    rw [mem_range_surgeryEquator_iff, mem_range_surgeryMeridian_iff]
    norm_num [testMeridian, surgeryMeridian]
  have hΓright (z : ℂ) (hz : C < z.re) :
      z ∈ range (horizontalPlanarArc R 1 ν) ↔ z.im = -4 * R * horizontalTraceRotation.im := by
    rw [← planeHandle_test_meridian hR hsmall z, hright (z, testMeridian) hz]
    simp only [testMeridian_mem_smoothed hR hsmall, and_true]
  have hnleft (p : ℂ × N) (hp : p.1.re < -C) :
      p ∈ nonpolarCylindricalTrace hR ↔
        (p.1.im = 0 ∧ p.2 ∈ nativeArcLift (range surgeryEquator)) ∨
        (p.1.im = 8 * R * horizontalTraceRotation.im ∧ p.2 ∈ nativeArcLift (range surgeryMeridian)) := by
    rw [mem_nonpolarCylindricalTrace]
    constructor
    · rintro ⟨b, v, hb, hv⟩
      rcases (hleft (p.1, b) hp).mp hb with ⟨hy, hb⟩ | ⟨hy, hb⟩
      · exact Or.inl ⟨hy, (mem_nativeArcLift _ _).mpr ⟨b, hb, v, hv⟩⟩
      · exact Or.inr ⟨hy, (mem_nativeArcLift _ _).mpr ⟨b, hb, v, hv⟩⟩
    · rintro (⟨hy, hb⟩ | ⟨hy, hb⟩)
      · obtain ⟨b, hb, v, hv⟩ := (mem_nativeArcLift _ _).mp hb
        exact ⟨b, v, (hleft (p.1, b) hp).mpr (Or.inl ⟨hy, hb⟩), hv⟩
      · obtain ⟨b, hb, v, hv⟩ := (mem_nativeArcLift _ _).mp hb
        exact ⟨b, v, (hleft (p.1, b) hp).mpr (Or.inr ⟨hy, hb⟩), hv⟩
  have hnright (p : ℂ × N) (hp : C < p.1.re) :
      p ∈ nonpolarCylindricalTrace hR ↔
        p.1.im = -4 * R * horizontalTraceRotation.im ∧ p.2 ∈ nativeArcLift (smoothedSurgeryArc R) := by
    rw [mem_nonpolarCylindricalTrace]
    constructor
    · rintro ⟨b, v, hb, hv⟩
      obtain ⟨hy, hb⟩ := (hright (p.1, b) hp).mp hb
      exact ⟨hy, (mem_nativeArcLift _ _).mpr ⟨b, hb, v, hv⟩⟩
    · rintro ⟨hy, hb⟩
      obtain ⟨b, hb, v, hv⟩ := (mem_nativeArcLift _ _).mp hb
      exact ⟨b, v, (hright (p.1, b) hp).mpr ⟨hy, hb⟩, hv⟩
  refine ⟨C, hC, ?_, ?_⟩
  · intro p hp
    change (p ∈ nonpolarCylindricalTrace hR ∨ p ∈ _) ↔ _
    rw [hnleft p hp, mem_polarCylindricalTrace, hΓleft p.1 hp]
    rw [or_assoc, ← and_or_left]
    change (p.1.im = 0 ∧ p.2 ∈ nativeArcLift (range surgeryEquator)) ∨
      (p.1.im = 8 * R * horizontalTraceRotation.im ∧
        p.2 ∈ nativeArcLift (range surgeryMeridian) ∪ nativePolarEndCaps) ↔ _
    rw [nativeArcLift_equator, nativeArcLift_meridian_caps]
    rfl
  · intro p hp
    change (p ∈ nonpolarCylindricalTrace hR ∨ p ∈ _) ↔ _
    rw [hnright p hp, mem_polarCylindricalTrace, hΓright p.1 hp, ← and_or_left]
    rfl

end JainFirst.Pairwise.GraphTrace
