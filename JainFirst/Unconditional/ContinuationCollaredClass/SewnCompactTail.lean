module

public import JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy
public import JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection
import all JainFirst.Pairwise.NativeContinuationEndpointSewnCaps
import all JainFirst.StripCapsChart
import all JainFirst.StripCapsRadial

/-! The radial-to-compact-tail comparison under the literal retained
endpoint sewing.  Its full centre and attaching paths stay fixed. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCollaredClass

open Floer _root_.JainFirst.Pairwise.GraphTrace _root_.JainFirst.Pairwise
  _root_.JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- The actual raw transverse coordinate used by both original sewn caps. -/
def sewnRawInterval : C(CI,CI) where
  toFun t := ⟨Real.smoothTransition (2 * (t : ℝ) - 1),
    Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  continuous_toFun := (Real.smoothTransition.continuous.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)).subtype_mk _

@[simp] theorem sewnRawInterval_zero : sewnRawInterval 0 = 0 := by
  apply Subtype.ext
  simp [sewnRawInterval,Real.smoothTransition.zero_of_nonpos (by norm_num : (-1:ℝ) ≤ 0)]

@[simp] theorem sewnRawInterval_one : sewnRawInterval 1 = 1 := by
  apply Subtype.ext
  norm_num [sewnRawInterval]

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))

/-- The exact endpoint shear, held fixed throughout the tail homotopy. -/
def endpointSewingMap (e : ℝ) : C(CI × M,M) where
  toFun p := endpointShearedPath W e p.2 (Real.smoothTransition (2 * (p.1 : ℝ)))
  continuous_toFun := (contMDiff_planarGaugeMotion W).continuous.comp
    ((((continuous_const.sub (Real.smoothTransition.continuous.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst)))).mul
        continuous_const).neg).prodMk continuous_snd)

/-- At the lower boundary the same endpoint sewing has the original fixed
outgoing label; all compact coordinates remain untouched. -/
theorem endpointSewingMap_lower (e : ℝ)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (x : M) (hx : x ∈ cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile e) L) :
    endpointSewingMap W e (0,x) ∈ cobordismFixedBoundaryLower W.outgoingProfile L := by
  change endpointShearedPath W e x (Real.smoothTransition (2 * (0 : ℝ))) ∈ _
  rw [mul_zero,Real.smoothTransition.zero,endpointShearedPath_eq_graphBand W e 0 x hx.1]
  change cobordismFixedPlanarParam
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (0 * e))
      x.1.1.re ∈ range (cobordismFixedPlanarParam W.outgoingProfile) ∧
    (x.1.2,x.2) ∈ L
  constructor
  · refine ⟨x.1.1.re,?_⟩
    have he : PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (0 * e) =
        W.outgoingProfile := by
      funext y
      simp only [PlanarGraphContinuation.height,zero_mul,add_zero]
    rw [he]
  · exact hx.2

@[simp] theorem endpointSewingMap_upper (e : ℝ) (x : M) :
    endpointSewingMap W e (1,x) = x := by
  norm_num [endpointSewingMap,endpointShearedPath,
    Real.smoothTransition.one_of_one_le (by norm_num : (1:ℝ) ≤ 2)]

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))} {D : ContinuationData form}
  {lower upper : CI → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(CI,CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {clock : CI → ℝ} (hclock : Continuous clock)
  (u : ContinuationStrip D lower upper input output)
  {L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))}
  {U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
  (hUpper : ∀ c, upper c = U)
  (r : C(CI,CI)) (e : ℝ)
  (he : ∀ s, clock (r s) = e)
  {n : ℕ} {ψ : PartialDiffeomorph
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    𝓘(ℝ, BoundaryCoordinates n)
    (CobordismFixedBoundaryAmbient (ι → UnitSphere)) (BoundaryCoordinates n) ∞}
  {x : CobordismFixedBoundaryAmbient (ι → UnitSphere)}
  (G : CenteredBoundaryGeometry ψ x
    (cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile e) L) U)
  (hsource : ∀ s t, u.map (r s,t) ∈ ψ.source)
  (hsmall : ∀ s t, ‖ψ (u.map (r s,t))‖ < G.radius)

/-- The literal original raw compact tail, in its given longitudinal clock. -/
def actualRawCompactTail : C(Square,M) := u.map.comp (squareLengthReparam r)

/-- This family changes only the raw chart tail. The original endpoint
sewing and full transverse parametrization are fixed. -/
def actualSewnCompactTailFamily : C(CI × Square,M) :=
  sewSquareFamily (endpointSewingMap W e) sewnRawInterval
    (compactTailRadialFamily G (actualRawCompactTail u r) hsource hsmall)

include he in
/-- The endpoint at τ=1 is exactly the same flattened whole collar,
restricted to the original compact tail coordinate. -/
theorem actualSewnCompactTailFamily_finish (s t : CI) :
    actualSewnCompactTailFamily W u r e G hsource hsmall (1,(s,t)) =
      actualSewnWholeSquare W hclock u L hLower (r s,t) := by
  change endpointSewingMap W e
    (t,compactTailRadialFamily G (actualRawCompactTail u r) hsource hsmall
      (1,(s,sewnRawInterval t))) = _
  rw [compactTailRadialFamily_one]
  change endpointShearedPath W e
    (u.map (r s,sewnRawInterval t)) (Real.smoothTransition (2 * (t : ℝ))) =
      actualCollaredSquare W hclock u L hLower
        (r s,chordParameter (endpointSewnParameter t))
  rw [actualCollaredSquare_flattened,endpointSewnPath_parameter,he]
  have hraw : sewnRawInterval t =
      chordParameter (Real.smoothTransition (2 * (t : ℝ) - 1)) := by
    apply Subtype.ext
    simp only [sewnRawInterval,ContinuousMap.coe_mk,chordParameter]
    rw [projIcc_of_mem zero_le_one
      ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩]
  rw [hraw]

/-- The endpoint at τ=0 is the prescribed physical radial cap at its
original attaching slice, with precisely the original sewing formula. -/
theorem actualSewnCompactTailFamily_start (a : ℝ) (ha : r 1 = stripParameter a)
    (s t : CI) :
    actualSewnCompactTailFamily W u r e G hsource hsmall (0,(s,t)) =
      endpointSewnCap W e (stripChartCap ψ (stripMap u.map) a) (s,t) := by
  change endpointSewingMap W e
    (t,compactTailRadialFamily G (actualRawCompactTail u r) hsource hsmall
      (0,(s,sewnRawInterval t))) = _
  rw [compactTailRadialFamily_zero]
  change endpointShearedPath W e
    (ψ.symm (Real.smoothTransition (s : ℝ) • ψ (u.map (r 1,sewnRawInterval t))))
      (Real.smoothTransition (2 * (t : ℝ))) = _
  rw [ha]
  simp only [endpointSewnCap,stripChartCap,stripCapRadial,stripCapReparam,stripCapSlice,
    stripMap,sewnRawInterval,ContinuousMap.coe_mk,chordParameter]
  rw [projIcc_of_mem zero_le_one
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩]

include hLower he in
/-- The exact original horizontal labels hold throughout the constructed
homotopy, including the interval where the lower-band shear is nonzero. -/
theorem actualSewnCompactTailFamily_lower (τ s : CI) :
    actualSewnCompactTailFamily W u r e G hsource hsmall (τ,(s,0)) ∈
      cobordismFixedBoundaryLower W.outgoingProfile L := by
  apply sewSquareFamily_side (endpointSewingMap W e) sewnRawInterval _ 0
    sewnRawInterval_zero (endpointSewingMap_lower W e L)
  intro τ s
  apply compactTailRadialFamily_side G (actualRawCompactTail u r) hsource hsmall
    G.lower_image 0
  intro z
  change u.map (r z,0) ∈ _
  have hz := u.atLower (r z)
  rwa [hLower,he] at hz

include hUpper in
theorem actualSewnCompactTailFamily_upper (τ s : CI) :
    actualSewnCompactTailFamily W u r e G hsource hsmall (τ,(s,1)) ∈ U := by
  apply sewSquareFamily_side (endpointSewingMap W e) sewnRawInterval _ 1
    sewnRawInterval_one (fun x hx ↦ by simpa using hx)
  intro τ s
  apply compactTailRadialFamily_side G (actualRawCompactTail u r) hsource hsmall
    G.upper_image 1
  intro z
  change u.map (r z,1) ∈ _
  have hOne : (1 : CI) = chordFinish := by
    apply Subtype.ext
    rfl
  rw [hOne,← hUpper (r z)]
  exact u.atUpper (r z)

include G hsource hsmall he in
/-- Identify the actual signed cap class with its whole compact tail.
The proof constructs the fixed-full-path homotopy; it is not an input. -/
theorem signedCapClass_eq_whole_compact_tail
    (a : ℝ) (ha : r 1 = stripParameter a)
    (hcenter : ∀ t, u.map (r 0,t) = x)
    (cap : C(Square,M))
    (hcap : ∀ s t, cap (s,t) =
      endpointSewnCap W e (stripChartCap ψ (stripMap u.map) a) (s,t))
    (hc₀ : ∀ s, cap (s,0) ∈ cobordismFixedBoundaryLower W.outgoingProfile L)
    (hc₁ : ∀ s, cap (s,1) ∈ U) :
    signedSquareClass (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U)
        false true cap hc₀ hc₁ =
      signedSquareClass (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U)
        false true
        ((actualSewnWholeSquare W hclock u L hLower).comp (squareLengthReparam r))
        (fun s ↦ actualSewnWholeSquare_lower_mem W hclock u L hLower (r s))
        (fun s ↦ actualSewnWholeSquare_upper_mem W hclock u L U hLower hUpper (r s)) := by
  let F := actualSewnCompactTailFamily W u r e G hsource hsmall
  let Q := actualSewnWholeSquare W hclock u L hLower
  have hfinish : ∀ s t, F (1,(s,t)) = Q (r s,t) :=
    actualSewnCompactTailFamily_finish W hclock u hLower r e he G hsource hsmall
  let H : cap.Homotopy (Q.comp (squareLengthReparam r)) :=
    { toFun := F
      continuous_toFun := F.continuous
      map_zero_left := fun q ↦
        (actualSewnCompactTailFamily_start W u r e G hsource hsmall a ha q.1 q.2).trans
          (hcap q.1 q.2).symm
      map_one_left := fun q ↦ hfinish q.1 q.2 }
  apply signedSquareClass_eq_of_fixed_end_homotopy _ false true cap _ hc₀ hc₁ _ _ H
    (Q.curry (r 0)) (Q.curry (r 1))
  · exact actualSewnCompactTailFamily_lower W u hLower r e he G hsource hsmall
  · exact actualSewnCompactTailFamily_upper W u hUpper r e G hsource hsmall
  · intro τ t
    change F (τ,(0,t)) = Q (r 0,t)
    rw [← hfinish 0 t]
    change endpointSewingMap W e
      (t,compactTailRadialFamily G (actualRawCompactTail u r) hsource hsmall
        (τ,(0,sewnRawInterval t))) = endpointSewingMap W e
      (t,compactTailRadialFamily G (actualRawCompactTail u r) hsource hsmall
        (1,(0,sewnRawInterval t)))
    rw [compactTailRadialFamily_center _ _ _ _ hcenter,
      compactTailRadialFamily_center _ _ _ _ hcenter]
  · intro τ t
    change F (τ,(1,t)) = Q (r 1,t)
    rw [← hfinish 1 t]
    change endpointSewingMap W e
      (t,compactTailRadialFamily G (actualRawCompactTail u r) hsource hsmall
        (τ,(1,sewnRawInterval t))) = endpointSewingMap W e
      (t,compactTailRadialFamily G (actualRawCompactTail u r) hsource hsmall
        (1,(1,sewnRawInterval t)))
    rw [compactTailRadialFamily_attaching,compactTailRadialFamily_attaching]

end JainFirst.Unconditional.ContinuationCollaredClass
