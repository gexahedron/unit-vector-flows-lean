module

public import JainFirst.Pairwise.TrinePrescribedArcs
public import JainFirst.Pairwise.TrineLocalStripLift
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.Connected.Clopen
public import TauCeti.Geometry.Symplectic.Liouville.Linear

/-!
# Four separated frozen neighbourhoods of the actual trine chords

The neighbourhoods are closed metric balls in the actual sphere product.
They lie in the native coordinate charts and the prescribed model tubes,
and the two target involutions permute them. The companion strip module
proves stationarity whenever the complex structure is prescribed on this
region, using native scalar classification.

The local primitive is constructed as an actual differential one-form. Its
Stokes application to arbitrary boundary discs is a separate assertion and
is not proved in this module.
-/

@[expose] public noncomputable section

open Function Set Metric TauCeti Topology
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

open Floer Simplification14

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IS" => 𝓘(ℝ, Space)

/-- The bilinear coefficients of the primitive displayed in the manuscript. -/
def frozenEndPrimitivePairing : Space →L[ℝ] Space →L[ℝ] ℝ :=
  (-pL).smulRight qL + aL.smulRight bL + cL.smulRight dL

@[simp] theorem frozenEndPrimitivePairing_apply (z v : Space) :
    frozenEndPrimitivePairing z v =
      -z.1.2 * v.1.1 + z.2.1.1 * v.2.1.2 + z.2.2.1 * v.2.2.2 := by
  rfl

/-- The actual smooth linear one-form `-p dq + a db + c dd`. -/
def frozenEndPrimitiveForm : Space →L[ℝ] Space [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousLinearMap.liouvilleFormCLM ((2 : ℝ) • frozenEndPrimitivePairing)

theorem contDiff_frozenEndPrimitiveForm : ContDiff ℝ ∞ frozenEndPrimitiveForm :=
  frozenEndPrimitiveForm.contDiff

@[simp] theorem frozenEndPrimitiveForm_apply (z : Space) (v : Fin 1 → Space) :
    frozenEndPrimitiveForm z v = frozenEndPrimitivePairing z (v 0) := by
  simp [frozenEndPrimitiveForm]

/-- The exterior derivative is the actual standard native six-dimensional
area pairing, not merely a formal symbolic expression. -/
theorem extDeriv_frozenEndPrimitiveForm (z : Space) (v : Fin 2 → Space) :
    extDeriv frozenEndPrimitiveForm z v = area (v 0) (v 1) := by
  rw [frozenEndPrimitiveForm, ContinuousLinearMap.extDeriv_liouvilleFormCLM_apply]
  simp only [smul_apply, smul_eq_mul, frozenEndPrimitivePairing_apply]
  dsimp [area]
  ring

/-- The same identity with the actual native flat product form. -/
theorem extDeriv_frozenEndPrimitiveForm_native (z : Space) (v : Fin 2 → Space) :
    extDeriv frozenEndPrimitiveForm z v =
      (show ℝ from (Simplification15.BalancedNative.planeForm.prod
        (Simplification15.BalancedNative.planeForm.prod
          Simplification15.BalancedNative.planeForm)).eval₂ z (v 0) (v 1)) :=
  (extDeriv_frozenEndPrimitiveForm z v).trans (nativeFullForm_area z (v 0) (v 1)).symm

/-- The primitive restricts to zero on the flattened trine boundary plane. -/
theorem frozenEndPrimitiveForm_lower (z v : Space)
    (hp : z.1.2 = 0) (hb : v.2.1.2 = 0) (hd : v.2.2.2 = 0) :
    frozenEndPrimitiveForm z ![v] = 0 := by
  simp [frozenEndPrimitiveForm_apply, frozenEndPrimitivePairing_apply, hp, hb, hd]

/-- It also restricts to zero on the flattened equator boundary plane. -/
theorem frozenEndPrimitiveForm_upper (z v : Space)
    (hp : z.1.2 = 0) (ha : z.2.1.1 = 0) (hc : z.2.2.1 = 0) :
    frozenEndPrimitiveForm z ![v] = 0 := by
  simp [frozenEndPrimitiveForm_apply, frozenEndPrimitivePairing_apply, hp, ha, hc]

/-- Factor swapping preserves the actual product metric. -/
theorem swapLast_dist (p q : TrineProduct) : dist (swapLast p) (swapLast q) = dist p q := by
  simp only [swapLast_apply, Prod.dist_eq]
  rw [max_comm (dist p.2.2 q.2.2) (dist p.2.1 q.2.1)]

/-- The simultaneous antipode preserves the actual product metric. -/
theorem ambientAntipode_dist (p q : TrineProduct) :
    dist (ambientAntipode p) (ambientAntipode q) = dist p q := by
  simp only [ambientAntipode, Prod.dist_eq, Subtype.dist_eq]
  simp only [coe_neg_sphere, dist_neg_neg]

/-- The factor swap exchanges the two circles and preserves the endpoint. -/
theorem swapLast_globalArcEndPoint (other input : Bool) :
    swapLast (globalArcEndPoint other input) = globalArcEndPoint (!other) input := by
  cases other <;> simp [globalArcEndPoint, circleMap, otherAmbientMap, swapLast_apply]

/-- The antipode exchanges the two endpoints on each clean circle. -/
theorem ambientAntipode_globalArcEndPoint (other input : Bool) :
    ambientAntipode (globalArcEndPoint other input) = globalArcEndPoint other (!input) := by
  have hperiod : circleMap other (axisPoint (0 + 2 * Real.pi)) = circleMap other (axisPoint 0) := by
    cases other
    · exact ambientMap_axis_periodic 0
    · exact congrArg swapLast (ambientMap_axis_periodic 0)
  cases input
  · change ambientAntipode (circleMap other (axisPoint 0)) = circleMap other (axisPoint Real.pi)
    rw [← circleMap_antipodalLift]
    congr 1
    apply Subtype.ext
    simp [antipodalLift, antipodalLinear_apply, axisPoint]
  · change ambientAntipode (circleMap other (axisPoint Real.pi)) = circleMap other (axisPoint 0)
    rw [← circleMap_antipodalLift]
    have he : antipodalLift (axisPoint Real.pi) = axisPoint (0 + 2 * Real.pi) := by
      apply Subtype.ext
      simp [antipodalLift, antipodalLinear_apply, axisPoint, two_mul]
    rw [he]
    exact hperiod

/-- The closed coordinate-contained neighbourhood of a named chord. -/
def frozenEndNeighbourhood (r : ℝ) (b : Bool × Bool) : Set TrineProduct :=
  closedBall (globalArcEndPoint b.1 b.2) r

/-- The union of the four frozen end neighbourhoods. -/
def frozenEndRegion (r : ℝ) : Set TrineProduct := ⋃ b, frozenEndNeighbourhood r b

/-- The actual positive angular branch chart on either clean circle. Its
source is an open subset of the native six-dimensional coordinate domain. -/
def frozenEndCoordinateChart (other : Bool) :
    PartialDiffeomorph IS I₃ ambientDomain TrineProduct ∞ :=
  positivePairChart.trans (modelSwap other).toPartialDiffeomorph

@[simp] theorem frozenEndCoordinateChart_apply (other : Bool) (z : ambientDomain) :
    frozenEndCoordinateChart other z = circleMap other z := by
  change (modelSwap other).toPartialDiffeomorph.toPartialEquiv (positivePairChart z) = _
  rw [Diffeomorph.toPartialDiffeomorph_toPartialEquiv]
  simp only [Equiv.toPartialEquiv_apply]
  have he : positivePairChart z = ambientMap z := by
    simp only [positivePairChart, PartialDiffeomorph.coe_restrOpen, positiveChart, branchChart_apply]
  rw [he]
  exact modelSwap_ambientMap other z

/-- The actual native area pulls back to the exterior derivative of the
constructed common primitive in these very charts. -/
theorem frozenEndCoordinateChart_pullback_primitive (other : Bool)
    (z : ambientDomain) (v w : Space) :
    trineProductForm.eval₂ (frozenEndCoordinateChart other z)
      (mfderiv IS I₃ (frozenEndCoordinateChart other) z v)
      (mfderiv IS I₃ (frozenEndCoordinateChart other) z w) =
        extDeriv frozenEndPrimitiveForm (z : Space) ![v, w] := by
  have he : (frozenEndCoordinateChart other : ambientDomain → TrineProduct) = circleMap other :=
    funext (frozenEndCoordinateChart_apply other)
  rw [he]
  exact (circleMap_area other z v w).trans (extDeriv_frozenEndPrimitiveForm (z : Space) ![v, w]).symm

/-- The actual lower support is exactly the first flattened boundary plane
on the source of each selected chart. -/
theorem frozenEndCoordinateChart_lower_iff (other : Bool) (z : ambientDomain)
    (hz : z ∈ (frozenEndCoordinateChart other).source) :
    frozenEndCoordinateChart other z ∈ globalTrine ↔
      z.val.1.2 = 0 ∧ z.val.2.1.2 = 0 ∧ z.val.2.2.2 = 0 := by
  have hpos : z ∈ positivePairChart.source := hz.1
  rw [positivePairChart, PartialDiffeomorph.restrOpen_source] at hpos
  rw [frozenEndCoordinateChart_apply]
  exact circleMap_trine_iff other z hpos.2

/-- The actual upper support is exactly the second flattened boundary plane. -/
theorem frozenEndCoordinateChart_upper_iff (other : Bool) (z : ambientDomain) :
    frozenEndCoordinateChart other z ∈ globalEquators ↔
      z.val.1.2 = 0 ∧ z.val.2.1.1 = 0 ∧ z.val.2.2.1 = 0 := by
  rw [frozenEndCoordinateChart_apply]
  exact circleMap_equators_iff other z

/-- The admissible open chart neighbourhood of one end. The strict first
coordinate bound excludes the midpoint of every displayed nonconstant arc. -/
def frozenEndAmbientOpen (b : Bool × Bool) : Set TrineProduct :=
  (frozenEndCoordinateChart b.1).target ∩
    (modelSwap b.1 '' (localModelTube : Set TrineProduct)) ∩
      {p | 1 / 2 < |((p.1 : Vec3) 0)|}

theorem isOpen_frozenEndAmbientOpen (b : Bool × Bool) : IsOpen (frozenEndAmbientOpen b) := by
  refine ((frozenEndCoordinateChart b.1).open_target.inter
    ((modelSwap b.1).toHomeomorph.isOpenMap _ localModelTube.isOpen)).inter ?_
  exact isOpen_lt continuous_const
    ((((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).comp
      continuous_subtype_val).comp continuous_fst).abs)

theorem globalArcEndPoint_mem_frozenEndAmbientOpen (b : Bool × Bool) :
    globalArcEndPoint b.1 b.2 ∈ frozenEndAmbientOpen b := by
  let q := endAngle false b.2
  have hq : q ∈ Icc (0 : ℝ) Real.pi := by
    dsimp [q, endAngle, arcEnd]
    split_ifs
    · exact ⟨Real.pi_pos.le, le_rfl⟩
    · exact ⟨le_rfl, Real.pi_pos.le⟩
  have haxis := axisPoint_mem_positivePairChart hq
  have hchart : axisPoint q ∈ (frozenEndCoordinateChart b.1).source := by
    change axisPoint q ∈ positivePairChart.source ∧
      positivePairChart (axisPoint q) ∈ (modelSwap b.1).toPartialDiffeomorph.toPartialEquiv.source
    rw [Diffeomorph.toPartialDiffeomorph_toPartialEquiv]
    exact ⟨haxis, mem_univ _⟩
  have hechart : frozenEndCoordinateChart b.1 (axisPoint q) =
      globalArcEndPoint b.1 b.2 := by
    rw [frozenEndCoordinateChart_apply]
    rfl
  have htarget : globalArcEndPoint b.1 b.2 ∈ (frozenEndCoordinateChart b.1).target :=
    hechart ▸ (frozenEndCoordinateChart b.1).map_source hchart
  have hmodel : ambientMap (axisPoint q) ∈ localModelTube :=
    cleanCircle_subset_localModelTube (by
      rw [cleanCircle_eq_axis_range]
      exact mem_range_self q)
  have he : modelSwap b.1 (ambientMap (axisPoint q)) = globalArcEndPoint b.1 b.2 :=
    modelSwap_ambientMap b.1 (axisPoint q)
  refine ⟨⟨htarget, ⟨ambientMap (axisPoint q), hmodel, he⟩⟩, ?_⟩
  change 1 / 2 < |((globalArcEndPoint b.1 b.2).1 : Vec3) 0|
  rw [globalArcEndPoint, circleMap_axisPoint_firstCoordinate]
  cases h : b.2 <;> norm_num [endAngle, arcEnd, h]

private theorem exists_uniform_closedBall_subset {ι X : Type*}
    [Fintype ι] [Nonempty ι] [MetricSpace X]
    (c : ι → X) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hc : ∀ i, c i ∈ U i) :
    ∃ r > 0, ∀ i, closedBall (c i) r ⊆ U i := by
  have h : ∀ i, ∃ r > 0, closedBall (c i) r ⊆ U i := by
    intro i
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hU i) (c i) (hc i)
    exact ⟨r / 2, by positivity, (closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr hsub using h
  let d := Finset.univ.inf' Finset.univ_nonempty r
  refine ⟨d, (Finset.lt_inf'_iff _).mpr (fun i _ ↦ hr i), ?_⟩
  intro i
  exact (closedBall_subset_closedBall (Finset.inf'_le _ (Finset.mem_univ i))).trans (hsub i)

/-- One positive radius supplies four pairwise disjoint closed neighbourhoods
inside the actual coordinate charts and full local model tubes. -/
theorem exists_frozenEndRadius :
    ∃ r > 0,
      (∀ b, frozenEndNeighbourhood r b ⊆ frozenEndAmbientOpen b) ∧
      Pairwise (fun b c : Bool × Bool ↦
        Disjoint (frozenEndNeighbourhood r b) (frozenEndNeighbourhood r c)) := by
  obtain ⟨r, hr, hsub⟩ := exists_uniform_closedBall_subset
    (fun b : Bool × Bool ↦ globalArcEndPoint b.1 b.2) frozenEndAmbientOpen
    isOpen_frozenEndAmbientOpen globalArcEndPoint_mem_frozenEndAmbientOpen
  let sep : (Bool × Bool) × (Bool × Bool) → ℝ :=
    fun p ↦ if p.1 = p.2 then 1 else
      dist (globalArcEndPoint p.1.1 p.1.2) (globalArcEndPoint p.2.1 p.2.2) / 3
  have hsep : ∀ p, 0 < sep p := by
    intro p
    dsimp [sep]
    split_ifs with h
    · norm_num
    · exact div_pos (dist_pos.mpr (globalArcEndPoint_injective.ne h)) (by norm_num)
  let d := Finset.univ.inf' Finset.univ_nonempty sep
  have hd : 0 < d := (Finset.lt_inf'_iff _).mpr (fun p _ ↦ hsep p)
  refine ⟨min r d, lt_min hr hd, ?_, ?_⟩
  · intro b
    exact (closedBall_subset_closedBall (min_le_left r d)).trans (hsub b)
  · intro b c hbc
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hb := mem_closedBall.mp hp
    have hc := mem_closedBall.mp hq
    have hd' := Finset.inf'_le sep (Finset.mem_univ (b, c))
    change d ≤ sep (b, c) at hd'
    have hdist : 0 < dist (globalArcEndPoint b.1 b.2) (globalArcEndPoint c.1 c.2) :=
      dist_pos.mpr (globalArcEndPoint_injective.ne hbc)
    have htri := dist_triangle (globalArcEndPoint b.1 b.2) p (globalArcEndPoint c.1 c.2)
    rw [dist_comm (globalArcEndPoint b.1 b.2) p] at htri
    simp only [sep, hbc, ↓reduceIte] at hd'
    have hmin := min_le_right r d
    nlinarith

/-- Each named chord is in the interior of its frozen closed neighbourhood. -/
theorem globalArcEndPoint_mem_interior_frozenEndNeighbourhood (r : ℝ) (hr : 0 < r)
    (b : Bool × Bool) :
    globalArcEndPoint b.1 b.2 ∈ interior (frozenEndNeighbourhood r b) :=
  mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ hr)

/-- The four-neighbourhood region is closed. -/
theorem isClosed_frozenEndRegion (r : ℝ) : IsClosed (frozenEndRegion r) :=
  isClosed_iUnion_of_finite (fun _ ↦ isClosed_closedBall)

/-- The actual symplectic factor swap permutes the four frozen pieces. -/
theorem swapLast_mem_frozenEndNeighbourhood (r : ℝ) (b : Bool × Bool) (p : TrineProduct) :
    swapLast p ∈ frozenEndNeighbourhood r (!b.1, b.2) ↔
      p ∈ frozenEndNeighbourhood r b := by
  change dist (swapLast p) (globalArcEndPoint (!b.1) b.2) ≤ r ↔ _
  rw [← swapLast_globalArcEndPoint, swapLast_dist]
  rfl

/-- The actual anti-symplectic antipode permutes the four frozen pieces. -/
theorem ambientAntipode_mem_frozenEndNeighbourhood (r : ℝ) (b : Bool × Bool)
    (p : TrineProduct) :
    ambientAntipode p ∈ frozenEndNeighbourhood r (b.1, !b.2) ↔
      p ∈ frozenEndNeighbourhood r b := by
  change dist (ambientAntipode p) (globalArcEndPoint b.1 (!b.2)) ≤ r ↔ _
  rw [← ambientAntipode_globalArcEndPoint, ambientAntipode_dist]
  rfl

/-- The factor swap carries each closed piece onto its paired piece. -/
theorem swapLast_image_frozenEndNeighbourhood (r : ℝ) (b : Bool × Bool) :
    swapLast '' frozenEndNeighbourhood r b = frozenEndNeighbourhood r (!b.1, b.2) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (swapLast_mem_frozenEndNeighbourhood r b q).mpr hq
  · intro hp
    refine ⟨swapLast p, ?_, swapLast_twice p⟩
    have h := (swapLast_mem_frozenEndNeighbourhood r (!b.1, b.2) p).mpr hp
    simpa only [Bool.not_not] using h

/-- The antipode carries each closed piece onto its paired piece. -/
theorem ambientAntipode_image_frozenEndNeighbourhood (r : ℝ) (b : Bool × Bool) :
    ambientAntipode '' frozenEndNeighbourhood r b = frozenEndNeighbourhood r (b.1, !b.2) := by
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (ambientAntipode_mem_frozenEndNeighbourhood r b q).mpr hq
  · intro hp
    refine ⟨ambientAntipode p, ?_, ambientAntipode_twice p⟩
    have h := (ambientAntipode_mem_frozenEndNeighbourhood r (b.1, !b.2) p).mpr hp
    simpa only [Bool.not_not] using h

/-- The complete frozen region is invariant under the symplectic symmetry. -/
theorem swapLast_mem_frozenEndRegion (r : ℝ) (p : TrineProduct) :
    swapLast p ∈ frozenEndRegion r ↔ p ∈ frozenEndRegion r := by
  constructor
  · intro hp
    obtain ⟨b, hb⟩ := mem_iUnion.mp hp
    apply mem_iUnion.mpr
    refine ⟨(!b.1, b.2), ?_⟩
    have h := (swapLast_mem_frozenEndNeighbourhood r (!b.1, b.2) p)
    exact h.mp (by simpa only [Bool.not_not] using hb)
  · intro hp
    obtain ⟨b, hb⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨(!b.1, b.2), (swapLast_mem_frozenEndNeighbourhood r b p).mpr hb⟩

/-- The complete frozen region is invariant under the reversing symmetry. -/
theorem ambientAntipode_mem_frozenEndRegion (r : ℝ) (p : TrineProduct) :
    ambientAntipode p ∈ frozenEndRegion r ↔ p ∈ frozenEndRegion r := by
  constructor
  · intro hp
    obtain ⟨b, hb⟩ := mem_iUnion.mp hp
    apply mem_iUnion.mpr
    refine ⟨(b.1, !b.2), ?_⟩
    have h := (ambientAntipode_mem_frozenEndNeighbourhood r (b.1, !b.2) p)
    exact h.mp (by simpa only [Bool.not_not] using hb)
  · intro hp
    obtain ⟨b, hb⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨(b.1, !b.2),
      (ambientAntipode_mem_frozenEndNeighbourhood r b p).mpr hb⟩

/-- A continuous map from a connected source, with image in the four disjoint
closed neighbourhoods, lies in a single one. This applies to compactified
strips and discs before imposing any differential equation. -/
theorem continuous_map_one_frozenEndNeighbourhood
    {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] [Nonempty A]
    (r : ℝ)
    (hdisj : Pairwise (fun b c : Bool × Bool ↦
      Disjoint (frozenEndNeighbourhood r b) (frozenEndNeighbourhood r c)))
    (f : A → TrineProduct) (hf : Continuous f)
    (himage : ∀ a, f a ∈ frozenEndRegion r) :
    ∃ b, ∀ a, f a ∈ frozenEndNeighbourhood r b := by
  obtain ⟨b, hb⟩ := mem_iUnion.mp (himage (Classical.arbitrary A))
  let S : Set A := f ⁻¹' frozenEndNeighbourhood r b
  have hclosed : IsClosed S := isClosed_closedBall.preimage hf
  have hcompl : Sᶜ = ⋃ c : {c : Bool × Bool // c ≠ b},
      f ⁻¹' frozenEndNeighbourhood r c.val := by
    ext a
    constructor
    · intro ha
      obtain ⟨c, hc⟩ := mem_iUnion.mp (himage a)
      have hcb : c ≠ b := by
        intro he
        apply ha
        change f a ∈ frozenEndNeighbourhood r b
        simpa only [he] using hc
      exact mem_iUnion.mpr ⟨⟨c, hcb⟩, hc⟩
    · intro ha
      obtain ⟨c, hc⟩ := mem_iUnion.mp ha
      intro hab
      exact Set.disjoint_left.mp (hdisj c.property) hc hab
  have hopen : IsOpen S := by
    apply isClosed_compl_iff.mp
    rw [hcompl]
    exact isClosed_iUnion_of_finite (fun _ ↦ isClosed_closedBall.preimage hf)
  have he : S = univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ
    ⟨Classical.arbitrary A, hb⟩
  exact ⟨b, fun a ↦ by change a ∈ S; rw [he]; trivial⟩

end JainFirst.Pairwise.TrineAmbient
