module

public import JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection
public import JainFirst.Pairwise.NativeContinuationEndpointActualSewing
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarSewing

/-!
# The original collared class and its exact endpoint corrections

The smoothing used by the retained endpoint caps reparametrizes each
complete collar end.  The identity below keeps both resulting correction
chains explicitly.  For two strips with the same full ends these chains
cancel, giving the original class difference required in the manuscript.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace NativeContinuationBoundaryCollar
open Unconditional.ContinuationCollaredClass

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Square" => ChordInterval × ChordInterval

/-- The literal transverse parameter already used by the original caps. -/
def retainedSewnInterval : C(ChordInterval, ChordInterval) :=
  ⟨fun t ↦ chordParameter (endpointSewnParameter t),
    continuous_projIcc.comp
      (contDiff_endpointSewnParameter.continuous.comp continuous_subtype_val)⟩

@[simp] theorem retainedSewnInterval_zero : retainedSewnInterval 0 = 0 := by
  change chordParameter (endpointSewnParameter (0 : ℝ)) = 0
  simp only [endpointSewnParameter_zero, chordParameter, projIcc_left]
  rfl

@[simp] theorem retainedSewnInterval_one : retainedSewnInterval 1 = 1 := by
  change chordParameter (endpointSewnParameter (1 : ℝ)) = 1
  simp only [endpointSewnParameter_one, chordParameter, projIcc_right]
  rfl

/-- The existing explicit interpolation, retained as a continuous map. -/
def retainedSewnParameterHomotopy : C(Square, ChordInterval) :=
  ⟨actualSewnParameterHomotopy, continuous_actualSewnParameterHomotopy⟩

private theorem retainedSewnParameterHomotopy_start (t : ChordInterval) :
    retainedSewnParameterHomotopy (0, t) = t := by
  simpa only [retainedSewnParameterHomotopy, ContinuousMap.coe_mk,
    show chordStart = (0 : ChordInterval) from rfl] using
    actualSewnParameterHomotopy_start t

private theorem retainedSewnParameterHomotopy_finish (t : ChordInterval) :
    retainedSewnParameterHomotopy (1, t) = retainedSewnInterval t := by
  simpa only [retainedSewnParameterHomotopy, retainedSewnInterval, ContinuousMap.coe_mk,
    show chordFinish = (1 : ChordInterval) from rfl] using
    actualSewnParameterHomotopy_finish t

private theorem retainedSewnParameterHomotopy_lower (τ : ChordInterval) :
    retainedSewnParameterHomotopy (τ, 0) = 0 := by
  simpa only [retainedSewnParameterHomotopy, ContinuousMap.coe_mk,
    show chordStart = (0 : ChordInterval) from rfl] using
    actualSewnParameterHomotopy_lower τ

private theorem retainedSewnParameterHomotopy_upper (τ : ChordInterval) :
    retainedSewnParameterHomotopy (τ, 1) = 1 := by
  simpa only [retainedSewnParameterHomotopy, ContinuousMap.coe_mk,
    show chordFinish = (1 : ChordInterval) from rfl] using
    actualSewnParameterHomotopy_upper τ

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D : ContinuationData form}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(ChordInterval, CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {clock : ChordInterval → ℝ} (hclock : Continuous clock)
  (u : ContinuationStrip D lower upper input output)
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
  (U : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere)))
  (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)
  (hUpper : ∀ c, upper c = U)

theorem actualCollaredSquare_lower_mem (c : ChordInterval) :
    actualCollaredSquare W hclock u L hLower (c, 0) ∈
      cobordismFixedBoundaryLower W.outgoingProfile L := by
  have h := collaredSquare_collar
    (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous
    hclock u L hLower c chordStart
  have hh : lowerHalf chordStart = chordStart := by
    apply Subtype.ext
    norm_num [lowerHalf]
  rw [hh] at h
  change actualCollaredSquare W hclock u L hLower (c, 0) = _ at h
  rw [h]
  exact nativeCollar_zero_mem W.outgoingProfile W.incomingProfile clock u L hLower c

include hUpper in
theorem actualCollaredSquare_upper_mem (c : ChordInterval) :
    actualCollaredSquare W hclock u L hLower (c, 1) ∈ U := by
  have h := collaredSquare_original
    (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous
    hclock u L hLower c chordFinish
  have hh : upperHalf chordFinish = chordFinish := by
    apply Subtype.ext
    norm_num [upperHalf]
  rw [hh] at h
  change actualCollaredSquare W hclock u L hLower (c, 1) = _ at h
  rw [h, ← hUpper c]
  exact u.atUpper c

/-- The signed relative class of the original whole collared strip. -/
def actualCollaredClass :
    PolygonClass (TopCat.of M)
      (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U) :=
  signedSquareClass _ false true (actualCollaredSquare W hclock u L hLower)
    (actualCollaredSquare_lower_mem W hclock u L hLower)
    (actualCollaredSquare_upper_mem W hclock u L U hLower hUpper)

/-- The same whole square with the literal endpoint-cap parametrization. -/
def actualSewnWholeSquare : C(Square, M) :=
  (actualCollaredSquare W hclock u L hLower).comp
    (squareTransverseReparam retainedSewnInterval)

theorem actualSewnWholeSquare_lower_mem (c : ChordInterval) :
    actualSewnWholeSquare W hclock u L hLower (c, 0) ∈
      cobordismFixedBoundaryLower W.outgoingProfile L := by
  simpa only [actualSewnWholeSquare, ContinuousMap.comp_apply, squareTransverseReparam,
    ContinuousMap.coe_mk, retainedSewnInterval_zero] using
    actualCollaredSquare_lower_mem W hclock u L hLower c

include hUpper in
theorem actualSewnWholeSquare_upper_mem (c : ChordInterval) :
    actualSewnWholeSquare W hclock u L hLower (c, 1) ∈ U := by
  simpa only [actualSewnWholeSquare, ContinuousMap.comp_apply, squareTransverseReparam,
    ContinuousMap.coe_mk, retainedSewnInterval_one] using
    actualCollaredSquare_upper_mem W hclock u L U hLower hUpper c

def actualSewnWholeClass :
    PolygonClass (TopCat.of M)
      (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U) :=
  signedSquareClass _ false true (actualSewnWholeSquare W hclock u L hLower)
    (actualSewnWholeSquare_lower_mem W hclock u L hLower)
    (actualSewnWholeSquare_upper_mem W hclock u L U hLower hUpper)

/-- The full path correction at one original ordered collar end. -/
def actualCollarEndCorrection (s : ChordInterval) :
    PolygonClass (TopCat.of M)
      (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U) :=
  signedSquareClass _ false true
    ((actualCollaredSquare W hclock u L hLower).comp
      (squareEndParameterHomotopy retainedSewnParameterHomotopy s))
    (fun τ ↦ by
      change actualCollaredSquare W hclock u L hLower
        (s, retainedSewnParameterHomotopy (τ, 0)) ∈ _
      rw [retainedSewnParameterHomotopy_lower]
      exact actualCollaredSquare_lower_mem W hclock u L hLower s)
    (fun τ ↦ by
      change actualCollaredSquare W hclock u L hLower
        (s, retainedSewnParameterHomotopy (τ, 1)) ∈ _
      rw [retainedSewnParameterHomotopy_upper]
      exact actualCollaredSquare_upper_mem W hclock u L U hLower hUpper s)

/-- Exact comparison with the unflattened original collar.  Both explicit
full-end correction chains are retained with their actual signs. -/
theorem actualSewnWholeClass_eq_original_add_endCorrections :
    actualSewnWholeClass W hclock u L U hLower hUpper =
      actualCollaredClass W hclock u L U hLower hUpper +
        actualCollarEndCorrection W hclock u L U hLower hUpper 1 -
        actualCollarEndCorrection W hclock u L U hLower hUpper 0 := by
  exact signedSquareClass_transverse_reparam_correction _ false true
    (actualCollaredSquare W hclock u L hLower)
    (actualCollaredSquare_lower_mem W hclock u L hLower)
    (actualCollaredSquare_upper_mem W hclock u L U hLower hUpper)
    retainedSewnInterval retainedSewnInterval_zero retainedSewnInterval_one
    retainedSewnParameterHomotopy retainedSewnParameterHomotopy_start
    retainedSewnParameterHomotopy_finish retainedSewnParameterHomotopy_lower
    retainedSewnParameterHomotopy_upper

/-- Interior continuation data and the interior clock may vary. Equal
endpoint clock values and the original full ordered ends identify both
complete sewn paths, so the exact correction chains still cancel. -/
theorem actualSewnWholeClass_sub_eq_original_of_endClocks
    {D' : ContinuationData form}
    {lower' upper' : ChordInterval → Set M}
    {clock' : ChordInterval → ℝ} (hclock' : Continuous clock')
    (v : ContinuationStrip D' lower' upper' input output)
    (hLower' : ∀ c, lower' c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)) L)
    (hUpper' : ∀ c, upper' c = U)
    (hStart : clock chordStart = clock' chordStart)
    (hFinish : clock chordFinish = clock' chordFinish) :
    actualSewnWholeClass W hclock u L U hLower hUpper -
        actualSewnWholeClass W hclock' v L U hLower' hUpper' =
      actualCollaredClass W hclock u L U hLower hUpper -
        actualCollaredClass W hclock' v L U hLower' hUpper' := by
  apply signedSquareClass_transverse_reparam_sub _ false true
    (actualCollaredSquare W hclock u L hLower)
    (actualCollaredSquare W hclock' v L hLower')
    (actualCollaredSquare_lower_mem W hclock u L hLower)
    (actualCollaredSquare_upper_mem W hclock u L U hLower hUpper)
    (actualCollaredSquare_lower_mem W hclock' v L hLower')
    (actualCollaredSquare_upper_mem W hclock' v L U hLower' hUpper')
    _ _ retainedSewnInterval retainedSewnInterval_zero retainedSewnInterval_one
    retainedSewnParameterHomotopy retainedSewnParameterHomotopy_start
    retainedSewnParameterHomotopy_finish retainedSewnParameterHomotopy_lower
    retainedSewnParameterHomotopy_upper
  · intro t
    change actualCollaredSquare W hclock u L hLower (chordStart, t) =
      actualCollaredSquare W hclock' v L hLower' (chordStart, t)
    rw [actualCollaredSquare_output, actualCollaredSquare_output, hStart]
  · intro t
    change actualCollaredSquare W hclock u L hLower (chordFinish, t) =
      actualCollaredSquare W hclock' v L hLower' (chordFinish, t)
    rw [actualCollaredSquare_input, actualCollaredSquare_input, hFinish]

/-- The original full ordered ends suffice to cancel the correction
chains between two solutions of the same comparison problem. -/
theorem actualSewnWholeClass_sub_eq_original
    (v : ContinuationStrip D lower upper input output) :
    actualSewnWholeClass W hclock u L U hLower hUpper -
        actualSewnWholeClass W hclock v L U hLower hUpper =
      actualCollaredClass W hclock u L U hLower hUpper -
        actualCollaredClass W hclock v L U hLower hUpper := by
  exact actualSewnWholeClass_sub_eq_original_of_endClocks W hclock u L U hLower hUpper
    hclock v hLower hUpper rfl rfl

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
