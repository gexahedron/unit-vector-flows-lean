module

public import JainFirst.Pairwise.NativeContinuationEndpointSewnCaps
public import JainFirst.Pairwise.NativeContinuationBoundaryCollarSewing
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain

/-!
# The actual sewn continuation square and its common smooth finite window

The cap construction and the added-band collar use the same full paths,
after one explicit transverse reparametrization. This file proves that
identification at every longitudinal slice, including both compactified
ends. It then constructs a globally smooth finite window whose vertical
sides have exactly the cap's attaching parametrization.

The smoothness proof uses one global formula: the flattened lower part
reads the original lower boundary and applies the graph band; the upper
part reads the original strip. No smoothness of the unflattened piecewise
seam is assumed. The original datum, map, all compact coordinates, clock,
boundary labels and full end paths are retained.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace NativeContinuationBoundaryCollar

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}

/-- The literal published added-band collar, with no new map choice. -/
def actualCollaredSquare {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L) :
    C(Square, M) :=
  collaredSquare
    (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous
    hclock u L hlower

/-- Every full transverse slice of the actual collar is the sewn path
used by the caps. This includes all compact coordinates and both ends. -/
theorem actualCollaredSquare_eq_endpointSewnPath
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (c t : ChordInterval) :
    actualCollaredSquare W hclock u L hlower (c, t) =
      endpointSewnPath W (clock c) (fun r ↦ u.map (c, chordParameter r)) (t : ℝ) := by
  change adjoinedMap W.outgoingProfile W.incomingProfile clock u (c, 2 * (t : ℝ)) = _
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have hlabel : u.map (c, chordStart) ∈ cobordismFixedBoundaryLower
        (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L := by
      rw [← hlower c]
      exact u.atLower c
    have hzero : chordParameter (0 : ℝ) = chordStart := by
      simp only [chordParameter, projIcc_left]
    rw [adjoinedMap_eq_collar _ _ _ _ _ (by linarith),
      endpointSewnPath_lower_eq_graphBand W (clock c)
        (fun r ↦ u.map (c, chordParameter r)) ht (by simpa only [hzero] using hlabel.1)]
    simp only [nativeCollar, NativeContinuationBoundaryCollar.collar, hzero]
  · rw [adjoinedMap_eq_original W.outgoingProfile W.incomingProfile clock u L hlower
      _ (by linarith), endpointSewnPath, ite_eq_right ht]
    rfl

/-- The cap's explicit flattening reads exactly the same chosen collar,
for every real transverse parameter. -/
theorem actualCollaredSquare_flattened
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (c : ChordInterval) (t : ℝ) :
    actualCollaredSquare W hclock u L hlower (c, chordParameter (endpointSewnParameter t)) =
      endpointSewnPath W (clock c) (fun r ↦ u.map (c, chordParameter r))
        (endpointSewnParameter t) := by
  rw [actualCollaredSquare_eq_endpointSewnPath]
  have ht : (chordParameter (endpointSewnParameter t) : ℝ) = endpointSewnParameter t := by
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one (endpointSewnParameter_mem_Icc t))
  rw [ht]

/-- The negative full endpoint is the actual sewn original output path,
including its generally nonconstant planar band. -/
theorem actualCollaredSquare_output
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (t : ChordInterval) :
    actualCollaredSquare W hclock u L hlower (chordStart, t) =
      endpointSewnPath W (clock chordStart) (fun r ↦ output (chordParameter r)) (t : ℝ) := by
  rw [actualCollaredSquare_eq_endpointSewnPath]
  simp only [u.atOutput]

/-- The positive full endpoint retains the actual complete input path. -/
theorem actualCollaredSquare_input
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (t : ChordInterval) :
    actualCollaredSquare W hclock u L hlower (chordFinish, t) =
      endpointSewnPath W (clock chordFinish) (fun r ↦ input (chordParameter r)) (t : ℝ) := by
  rw [actualCollaredSquare_eq_endpointSewnPath]
  simp only [u.atInput]

/-- One global smooth formula for the flattened actual collared strip. -/
def actualSewnPhysicalMap (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (z : Point) : M :=
  endpointShearedPath W (clock (stripParameter z.1))
    (stripMap u.map (z.1, Real.smoothTransition (2 * z.2 - 1)))
    (Real.smoothTransition (2 * z.2))

/-- Global smoothness follows from closed-strip smoothness of the same
native solution and the actual physical clock. The seam is flattened once. -/
theorem contMDiff_actualSewnPhysicalMap {clock : ChordInterval → ℝ}
    (hclock : ContDiff ℝ ∞ (fun s : ℝ ↦ clock (stripParameter s)))
    (u : ContinuationStrip D lower upper input output) :
    ContMDiff 𝓘(ℝ, Point) I ∞ (actualSewnPhysicalMap W clock u) := by
  have ht : ContDiff ℝ ∞ (fun z : Point ↦ 2 * z.2) := contDiff_const.mul contDiff_snd
  have hθ : ContDiff ℝ ∞ (fun z : Point ↦ Real.smoothTransition (2 * z.2 - 1)) :=
    Real.smoothTransition.contDiff.comp (ht.sub contDiff_const)
  have hsource : ContMDiff 𝓘(ℝ, Point) 𝓘(ℝ, Point) ∞
      (fun z : Point ↦ (z.1, Real.smoothTransition (2 * z.2 - 1))) :=
    (contDiff_fst.prodMk hθ).contMDiff
  have hmaps : MapsTo
      (fun z : Point ↦ (z.1, Real.smoothTransition (2 * z.2 - 1))) univ closedStrip := by
    intro z _
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hu : ContMDiff 𝓘(ℝ, Point) I ∞
      (fun z : Point ↦ stripMap u.map (z.1, Real.smoothTransition (2 * z.2 - 1))) :=
    contMDiffOn_univ.mp (u.smooth.comp hsource.contMDiffOn hmaps)
  have hmotion : ContDiff ℝ ∞ (fun z : Point ↦
      -((1 - Real.smoothTransition (2 * z.2)) * clock (stripParameter z.1))) :=
    ((contDiff_const.sub (Real.smoothTransition.contDiff.comp ht)).mul
      (hclock.comp contDiff_fst)).neg
  exact (contMDiff_planarGaugeMotion W).comp (hmotion.contMDiff.prodMk hu)

/-- The smooth formula is exactly the original chosen collared square
under the cap's same transverse parameter. -/
theorem actualSewnPhysicalMap_readback
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (z : Point) :
    actualSewnPhysicalMap W clock u z =
      actualCollaredSquare W hclock u L hlower
        (stripParameter z.1, chordParameter (endpointSewnParameter z.2)) := by
  rw [actualCollaredSquare_flattened, endpointSewnPath_parameter]
  rfl

/-- The common finite window uses the original cut coordinates and the
same transverse parameter as both endpoint caps. -/
def actualSewnWindow (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (a b : ℝ) (z : Point) : M :=
  actualSewnPhysicalMap W clock u (a + (b - a) * z.1, z.2)

theorem contMDiff_actualSewnWindow {clock : ChordInterval → ℝ}
    (hclock : ContDiff ℝ ∞ (fun s : ℝ ↦ clock (stripParameter s)))
    (u : ContinuationStrip D lower upper input output) (a b : ℝ) :
    ContMDiff 𝓘(ℝ, Point) I ∞ (actualSewnWindow W clock u a b) := by
  have hs : ContDiff ℝ ∞ (fun z : Point ↦ (a + (b - a) * z.1, z.2)) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  exact (contMDiff_actualSewnPhysicalMap W hclock u).comp hs.contMDiff

/-- The entire finite window, including its boundary, is a literal
restriction and reparametrization of the retained collared square. -/
theorem actualSewnWindow_readback
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (a b : ℝ) (z : Point) :
    actualSewnWindow W clock u a b z =
      actualCollaredSquare W hclock u L hlower
        (stripParameter (a + (b - a) * z.1), chordParameter (endpointSewnParameter z.2)) :=
  actualSewnPhysicalMap_readback W hclock u L hlower _

/-- Exact left seam: the same finite cut and transverse flattening as the
negative cap. -/
theorem actualSewnWindow_left (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (a b t : ℝ) :
    actualSewnWindow W clock u a b (0, t) =
      endpointSewnPath W (clock (stripParameter a))
        (fun r ↦ stripMap u.map (a, r)) (endpointSewnParameter t) := by
  rw [endpointSewnPath_parameter]
  simp only [actualSewnWindow, actualSewnPhysicalMap, mul_zero, add_zero]

/-- Exact right seam for the positive cap. -/
theorem actualSewnWindow_right (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (a b t : ℝ) :
    actualSewnWindow W clock u a b (1, t) =
      endpointSewnPath W (clock (stripParameter b))
        (fun r ↦ stripMap u.map (b, r)) (endpointSewnParameter t) := by
  rw [endpointSewnPath_parameter]
  have hab : a + (b - a) = b := by ring
  simp only [actualSewnWindow, actualSewnPhysicalMap, mul_one, hab]

/-- The upper edge is the unchanged upper edge of the original strip. -/
theorem actualSewnWindow_upper (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (a b r : ℝ) :
    actualSewnWindow W clock u a b (r, 1) = stripMap u.map (a + (b - a) * r, 1) := by
  norm_num [actualSewnWindow, actualSewnPhysicalMap, endpointShearedPath,
    Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]

/-- The lower edge is the actual fixed outgoing graph with all original
compact lower coordinates. -/
theorem actualSewnWindow_lower_mem (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
    (a b r : ℝ) :
    actualSewnWindow W clock u a b (r, 0) ∈
      cobordismFixedBoundaryLower W.outgoingProfile L := by
  let c := stripParameter (a + (b - a) * r)
  have hlabel : u.map (c, chordStart) ∈ cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L := by
    rw [← hlower c]
    exact u.atLower c
  have heq : actualSewnWindow W clock u a b (r, 0) =
      nativeCollar W.outgoingProfile W.incomingProfile clock u (c, 0) := by
    have hzero : chordParameter (0 : ℝ) = chordStart := by
      simp only [chordParameter, projIcc_left]
    simp only [actualSewnWindow, actualSewnPhysicalMap, mul_zero, zero_sub,
      Real.smoothTransition.zero,
      Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
    rw [endpointShearedPath_eq_graphBand W (clock c) 0 (stripMap u.map (a + (b - a) * r, 0))
      (by simpa only [stripMap, hzero] using hlabel.1)]
    simp only [nativeCollar, NativeContinuationBoundaryCollar.collar, stripMap, hzero, c]
  rw [heq]
  exact nativeCollar_zero_mem W.outgoingProfile W.incomingProfile clock u L hlower c

theorem actualSewnWindow_upper_mem (clock : ChordInterval → ℝ)
    (u : ContinuationStrip D lower upper input output) (a b r : ℝ) :
    actualSewnWindow W clock u a b (r, 1) ∈ upper (stripParameter (a + (b - a) * r)) := by
  rw [actualSewnWindow_upper]
  simpa only [stripMap, chordParameter, projIcc_right] using
    u.atUpper (stripParameter (a + (b - a) * r))

/-- Linear interpolation between the original and the common flattened
transverse parameter, within the same closed interval. -/
def actualSewnParameterHomotopy (q : ChordInterval × ChordInterval) : ChordInterval :=
  ⟨(1 - (q.1 : ℝ)) * (q.2 : ℝ) + (q.1 : ℝ) * endpointSewnParameter q.2, by
    have hθ := endpointSewnParameter_mem_Icc (q.2 : ℝ)
    constructor
    · exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr q.1.property.2) q.2.property.1)
        (mul_nonneg q.1.property.1 hθ.1)
    · have h₀ := mul_nonneg (sub_nonneg.mpr q.1.property.2)
        (sub_nonneg.mpr q.2.property.2)
      have h₁ := mul_nonneg q.1.property.1 (sub_nonneg.mpr hθ.2)
      nlinarith⟩

theorem continuous_actualSewnParameterHomotopy : Continuous actualSewnParameterHomotopy := by
  have htime : Continuous (fun q : ChordInterval × ChordInterval ↦ (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun q : ChordInterval × ChordInterval ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact (((continuous_const.sub htime).mul ht).add
    (htime.mul (contDiff_endpointSewnParameter.continuous.comp ht))).subtype_mk _

@[simp] theorem actualSewnParameterHomotopy_start (t : ChordInterval) :
    actualSewnParameterHomotopy (chordStart, t) = t := by
  apply Subtype.ext
  change (1 - (0 : ℝ)) * (t : ℝ) + (0 : ℝ) * endpointSewnParameter t = (t : ℝ)
  ring

@[simp] theorem actualSewnParameterHomotopy_finish (t : ChordInterval) :
    actualSewnParameterHomotopy (chordFinish, t) =
      chordParameter (endpointSewnParameter t) := by
  apply Subtype.ext
  change (1 - (1 : ℝ)) * (t : ℝ) + (1 : ℝ) * endpointSewnParameter t = _
  have ht : (chordParameter (endpointSewnParameter t) : ℝ) = endpointSewnParameter t :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one (endpointSewnParameter_mem_Icc t))
  rw [ht]
  ring

@[simp] theorem actualSewnParameterHomotopy_lower (τ : ChordInterval) :
    actualSewnParameterHomotopy (τ, chordStart) = chordStart := by
  apply Subtype.ext
  change (1 - (τ : ℝ)) * (0 : ℝ) + (τ : ℝ) * endpointSewnParameter 0 = 0
  simp only [endpointSewnParameter_zero, mul_zero, add_zero]

@[simp] theorem actualSewnParameterHomotopy_upper (τ : ChordInterval) :
    actualSewnParameterHomotopy (τ, chordFinish) = chordFinish := by
  apply Subtype.ext
  change (1 - (τ : ℝ)) * (1 : ℝ) + (τ : ℝ) * endpointSewnParameter 1 = 1
  rw [endpointSewnParameter_one]
  ring

/-- The literal collared square is continuously deformed to its common
transverse smoothing. The two labelled horizontal edges stay pointwise
fixed; the complete vertical paths are retained with their actual
interpolating parametrization. -/
def actualSewnSquareHomotopy
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L) :
    C(ChordInterval × Square, M) where
  toFun q := actualCollaredSquare W hclock u L hlower
    (q.2.1, actualSewnParameterHomotopy (q.1, q.2.2))
  continuous_toFun := (actualCollaredSquare W hclock u L hlower).continuous.comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_actualSewnParameterHomotopy.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))

/-- All four required readbacks hold for one and the same homotopy. -/
theorem actualSewnSquareHomotopy_readbacks
    {clock : ChordInterval → ℝ} (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hlower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L) :
    (∀ q : Square, actualSewnSquareHomotopy W hclock u L hlower (chordStart, q) =
      actualCollaredSquare W hclock u L hlower q) ∧
    (∀ q : Square, actualSewnSquareHomotopy W hclock u L hlower (chordFinish, q) =
      actualCollaredSquare W hclock u L hlower
        (q.1, chordParameter (endpointSewnParameter q.2))) ∧
    (∀ τ c : ChordInterval,
      actualSewnSquareHomotopy W hclock u L hlower (τ, (c, chordStart)) =
        actualCollaredSquare W hclock u L hlower (c, chordStart)) ∧
    (∀ τ c : ChordInterval,
      actualSewnSquareHomotopy W hclock u L hlower (τ, (c, chordFinish)) =
        actualCollaredSquare W hclock u L hlower (c, chordFinish)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp only [actualSewnSquareHomotopy, ContinuousMap.coe_mk,
      actualSewnParameterHomotopy_start, actualSewnParameterHomotopy_finish,
      actualSewnParameterHomotopy_lower, actualSewnParameterHomotopy_upper]

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
