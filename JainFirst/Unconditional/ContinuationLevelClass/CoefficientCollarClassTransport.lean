module

public import JainFirst.Unconditional.ContinuationLevelClass.SignedSquareEndCorrection
public import JainFirst.Unconditional.ContinuationLevelClass.MovingCoefficientClassInclusion
public import JainFirst.Unconditional.ContinuationMovingCoefficientLabels.NativeView
public import JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection
public import Mathlib.Algebra.BigOperators.Fin
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarSewing
import all JainFirst.Pairwise.NativeContinuationBoundaryCollarCore

/-!
# The original moving square and its fixed-boundary collar

Shrinking only the literal lower collar gives a continuous homotopy in
the common coefficient labels. Its two full end families are retained as
signed correction squares. The same original chord and endpoint clock
identify those corrections; no end chain is declared zero.

This comparison concerns continuous representatives and integral classes.
It asserts no continuation equation for a collared or deformed map.
-/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer _root_.JainFirst.Pairwise
open Pairwise.GraphTrace Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalGraph
open Pairwise.NativeCylindricalBroken.Characters Pairwise.CylindricalGraphBraneAttachment
open Pairwise.NativeContinuationBoundaryCollar Pairwise.NativeCylindricalSelectedComparison
open ContinuationMovingCoefficientLabels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

private def collarShrinkParameter (q : Square) : CI :=
  ⟨(1 - (q.1 : ℝ)) * (q.2 : ℝ) + (q.1 : ℝ) * ((q.2 : ℝ) + 1) / 2, by
    have ht : 0 ≤ ((q.2 : ℝ) + 1) / 2 := by linarith [q.2.property.1]
    have ht' : ((q.2 : ℝ) + 1) / 2 ≤ 1 := by linarith [q.2.property.2]
    constructor
    · rw [mul_div_assoc]
      exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr q.1.property.2) q.2.property.1)
        (mul_nonneg q.1.property.1 ht)
    · have h₀ := mul_nonneg (sub_nonneg.mpr q.1.property.2)
        (sub_nonneg.mpr q.2.property.2)
      have h₁ := mul_nonneg q.1.property.1 (sub_nonneg.mpr ht')
      nlinarith⟩

private theorem continuous_collarShrinkParameter : Continuous collarShrinkParameter := by
  have hτ : Continuous (fun q : Square ↦ (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun q : Square ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  exact (((continuous_const.sub hτ).mul ht).add
    ((hτ.mul (ht.add continuous_const)).div_const 2)).subtype_mk _

private theorem collarShrinkParameter_zero (t : CI) :
    collarShrinkParameter (0, t) = t := by
  apply Subtype.ext
  simp [collarShrinkParameter]

private theorem collarShrinkParameter_one (t : CI) :
    collarShrinkParameter (1, t) = upperHalf t := by
  apply Subtype.ext
  simp [collarShrinkParameter, upperHalf]

private theorem collarShrinkParameter_lower (τ : CI) :
    collarShrinkParameter (τ, 0) = lowerHalf τ := by
  apply Subtype.ext
  simp [collarShrinkParameter, lowerHalf]

private theorem collarShrinkParameter_upper (τ : CI) :
    collarShrinkParameter (τ, 1) = 1 := by
  apply Subtype.ext
  dsimp [collarShrinkParameter]
  ring

private theorem coefficientSignedClass_congr
    {Y O : Type} [TopologicalSpace Y] (L : O → Set Y) (a b : O)
    {F G : C(Square, Y)} (h : F = G)
    (hF₀ : ∀ s, F (s, 0) ∈ L a) (hF₁ : ∀ s, F (s, 1) ∈ L b)
    (hG₀ : ∀ s, G (s, 0) ∈ L a) (hG₁ : ∀ s, G (s, 1) ∈ L b) :
    signedSquareClass L a b F hF₀ hF₁ = signedSquareClass L a b G hG₀ hG₁ := by
  subst G
  rfl

section CollarGeometry

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))

variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D : ContinuationData form}
  {lo up : CI → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(CI, CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {clock : CI → ℝ} (hclock : Continuous clock)
  (u : ContinuationStrip D lo up input output)
  (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
  (hLower : ∀ c, lo c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L)

private def nativeCollarShrink :
    (actualCollaredSquare W hclock u L hLower).Homotopy u.map where
  toFun q := actualCollaredSquare W hclock u L hLower
    (q.2.1, collarShrinkParameter (q.1, q.2.2))
  continuous_toFun := (actualCollaredSquare W hclock u L hLower).continuous.comp
    (continuous_snd.fst.prodMk (continuous_collarShrinkParameter.comp
      (continuous_fst.prodMk continuous_snd.snd)))
  map_zero_left := by
    rintro ⟨s, t⟩
    change actualCollaredSquare W hclock u L hLower
      (s, collarShrinkParameter (0, t)) = _
    rw [collarShrinkParameter_zero]
  map_one_left := by
    rintro ⟨s, t⟩
    change actualCollaredSquare W hclock u L hLower
      (s, collarShrinkParameter (1, t)) = _
    rw [collarShrinkParameter_one]
    exact collaredSquare_original
      (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous
      hclock u L hLower s t

private theorem nativeCollarShrink_lower (τ s : CI) :
    nativeCollarShrink W hclock u L hLower (τ, (s, 0)) =
      nativeCollar W.outgoingProfile W.incomingProfile clock u (s, (τ : ℝ)) := by
  change actualCollaredSquare W hclock u L hLower
    (s, collarShrinkParameter (τ, 0)) = _
  rw [collarShrinkParameter_lower]
  exact collaredSquare_collar
    (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous
    hclock u L hLower s τ

private theorem nativeCollarShrink_upper (τ s : CI) :
    nativeCollarShrink W hclock u L hLower (τ, (s, 1)) = u.map (s, 1) := by
  change actualCollaredSquare W hclock u L hLower
    (s, collarShrinkParameter (τ, 1)) = _
  rw [collarShrinkParameter_upper]
  have hOne : upperHalf (1 : CI) = 1 := by
    apply Subtype.ext
    norm_num [upperHalf]
  simpa only [actualCollaredSquare, hOne] using collaredSquare_original
    (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
    (contDiff_cylindricalTestProfile W.H (-W.C - 2)).continuous
    hclock u L hLower s 1

private theorem nativeCollarShrink_slice_congr
    {D' : ContinuationData form} {lo' up' : CI → Set M}
    {input' output' : C(CI, M)} {clock' : CI → ℝ} (hclock' : Continuous clock')
    (v : ContinuationStrip D' lo' up' input' output')
    (hLower' : ∀ c, lo' c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)) L)
    (e f : CI) (hEnd : ∀ t, u.map (e, t) = v.map (f, t))
    (hClock : clock e = clock' f) (τ t : CI) :
    nativeCollarShrink W hclock u L hLower (τ, (e, t)) =
      nativeCollarShrink W hclock' v L hLower' (τ, (f, t)) := by
  change actualCollaredSquare W hclock u L hLower
      (e, collarShrinkParameter (τ, t)) =
    actualCollaredSquare W hclock' v L hLower'
      (f, collarShrinkParameter (τ, t))
  rw [actualCollaredSquare_eq_endpointSewnPath, actualCollaredSquare_eq_endpointSewnPath,
    hClock]
  have hPath : (fun r : ℝ ↦ u.map (e, chordParameter r)) =
      (fun r : ℝ ↦ v.map (f, chordParameter r)) :=
    funext fun r ↦ hEnd (chordParameter r)
  rw [hPath]

end CollarGeometry

section ActualCoefficientTransport

variable {V E : Type} [Fintype E] [DecidableEq E]
  (G : Graph V E) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  (a : Dart E → Vec3)
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  (W : NativeCylindricalTestWindow hR) (s : Finset E)

local notation "Target" => CylindricalTarget edge
local notation "Form" => NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)
local notation "Support" => compactSupport edge (originalMovedLower G hRef upper hUpper a)
local notation "Low" => movingCoefficientLower G edge hRef upper hUpper a
local notation "High" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)
local notation "Track" prof:max => cobordismFixedBoundaryLower prof Support
local notation "Labels" => stripLabels Low High
local notation "OriginalLabels" => stripLabels (Track W.outgoingProfile) High

variable {D : ContinuationData
    (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))}
  {lo : CI → Set (CylindricalTarget edge)}
  {input output : C(CI, CylindricalTarget edge)}
  {clock : CI → ℝ} (hclock : Continuous clock)
  (u : ContinuationStrip D lo
    (fun _ ↦ JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s))
    input output)
  (hLower : ∀ c, lo c = cobordismFixedBoundaryLower
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c))
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))

include hLower in
omit [Fact (R < 1 / 8)] in
private theorem actualLowerCoefficientSubset : ∀ c, lo c ⊆ Low := by
  intro c
  rw [hLower c]
  exact physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a _

private theorem actualCollarShrink_lower_mem (τ c : CI) :
    nativeCollarShrink W hclock u Support hLower (τ, (c, 0)) ∈ Low := by
  rw [nativeCollarShrink_lower]
  apply physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a
    (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
      ((τ : ℝ) * clock c))
  have hc := u.atLower c
  rw [hLower c] at hc
  exact ⟨⟨(u.map (c, chordStart)).1.1.re, rfl⟩, hc.2⟩

private theorem actualCollarShrink_upper_mem (τ c : CI) :
    nativeCollarShrink W hclock u Support hLower (τ, (c, 1)) ∈ High := by
  rw [nativeCollarShrink_upper]
  exact u.atUpper c

/-- The complete original collar-shrinking family at one specified end,
read as a signed square in the actual common coefficient labels. -/
def actualCoefficientCollarEndCorrection (e : CI) :
    PolygonClass (TopCat.of Target) Labels :=
  signedSquareClass Labels false true
    { toFun q := actualCollaredSquare W hclock u Support hLower
        (e, ⟨(1 - (q.1 : ℝ)) * (q.2 : ℝ) +
          (q.1 : ℝ) * ((q.2 : ℝ) + 1) / 2, by
            exact (collarShrinkParameter q).property⟩)
      continuous_toFun := by
        exact (squareHomotopyEnd
          (nativeCollarShrink W hclock u Support hLower).toContinuousMap e).continuous }
    (by
      intro τ
      exact actualCollarShrink_lower_mem G edge hRef upper hUpper a W s hclock u hLower τ e)
    (by
      intro τ
      exact actualCollarShrink_upper_mem G edge hRef upper hUpper a W s hclock u hLower τ e)

/-- The literal original solution class equals the inclusion image of its
original fixed-boundary collar, plus the two actual full-end corrections.
No end correction or full path has been suppressed. -/
theorem actual_coefficientClass_eq_collared_add_endCorrections :
    (coefficientView (by exact actualLowerCoefficientSubset G edge hRef upper hUpper a W hLower) u).polygonClass =
      PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
        OriginalLabels Labels (𝟙 (TopCat.of Target)) id
        (by
          intro b z hz
          change z ∈ Labels b
          exact physicalProfile_coefficientLabels_subset
            G edge hRef upper hUpper a hR s W.outgoingProfile b hz)
        (actualCollaredClass W hclock u Support High hLower (fun _ ↦ rfl)) +
      actualCoefficientCollarEndCorrection G edge hRef upper hUpper a W s hclock u hLower 1 -
      actualCoefficientCollarEndCorrection G edge hRef upper hUpper a W s hclock u hLower 0 := by
  have hPush :
      PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
        OriginalLabels Labels (𝟙 (TopCat.of Target)) id
        (by
          intro b z hz
          change z ∈ Labels b
          exact physicalProfile_coefficientLabels_subset
            G edge hRef upper hUpper a hR s W.outgoingProfile b hz)
        (actualCollaredClass W hclock u Support High hLower (fun _ ↦ rfl)) =
      signedSquareClass Labels false true (actualCollaredSquare W hclock u Support hLower)
        (fun c ↦ physicalProfile_subset_movingCoefficientLower G edge hRef upper hUpper a
          W.outgoingProfile (actualCollaredSquare_lower_mem W hclock u Support hLower c))
        (actualCollaredSquare_upper_mem W hclock u Support High hLower (fun _ ↦ rfl)) := by
    exact signedSquareClass_map OriginalLabels Labels false true
      (actualCollaredSquare W hclock u Support hLower)
      (actualCollaredSquare_lower_mem W hclock u Support hLower)
      (actualCollaredSquare_upper_mem W hclock u Support High hLower (fun _ ↦ rfl))
      (𝟙 (TopCat.of Target)) id
      (by
        intro b z hz
        change z ∈ Labels b
        exact physicalProfile_coefficientLabels_subset
          G edge hRef upper hUpper a hR s W.outgoingProfile b hz)
  rw [coefficientView_class_readback, hPush]
  exact signedSquareClass_homotopy_end_correction Labels false true
    (actualCollaredSquare W hclock u Support hLower) u.map _ _ _ _
    (nativeCollarShrink W hclock u Support hLower)
    (actualCollarShrink_lower_mem G edge hRef upper hUpper a W s hclock u hLower)
    (actualCollarShrink_upper_mem G edge hRef upper hUpper a W s hclock u hLower)

/-- The endpoint correction is determined by the full original slice and
its actual clock value. This includes the original input/output cases and
the full matching slices of a retained finite chain. -/
theorem actualCoefficientCollarEndCorrection_eq_of_slice_readback
    {D' : ContinuationData Form} {lo' : CI → Set Target}
    {input' output' : C(CI, Target)} {clock' : CI → ℝ} (hclock' : Continuous clock')
    (v : ContinuationStrip D' lo' (fun _ ↦ High) input' output')
    (hLower' : ∀ c, lo' c = Track
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)))
    (e f : CI) (hEnd : ∀ t, u.map (e, t) = v.map (f, t))
    (hClock : clock e = clock' f) :
    actualCoefficientCollarEndCorrection G edge hRef upper hUpper a W s hclock u hLower e =
      actualCoefficientCollarEndCorrection G edge hRef upper hUpper a W s
        hclock' v hLower' f := by
  have hMap :
      squareHomotopyEnd (nativeCollarShrink W hclock u Support hLower).toContinuousMap e =
      squareHomotopyEnd (nativeCollarShrink W hclock' v Support hLower').toContinuousMap f := by
    apply ContinuousMap.ext
    intro q
    exact nativeCollarShrink_slice_congr W hclock u Support hLower
      hclock' v hLower' e f hEnd hClock q.1 q.2
  exact coefficientSignedClass_congr Labels false true hMap _ _ _ _

/-- Two actual strips with the same original full ordered chords and
endpoint clocks have equal raw/coefficient and collared class differences
under the literal outgoing-graph inclusion. The interior data and clocks
may differ. -/
theorem actual_coefficientClass_sub_eq_collared_of_endClocks
    {D' : ContinuationData Form} {lo' : CI → Set Target}
    {clock' : CI → ℝ} (hclock' : Continuous clock')
    (v : ContinuationStrip D' lo' (fun _ ↦ High) input output)
    (hLower' : ∀ c, lo' c = Track
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)))
    (hStart : clock chordStart = clock' chordStart)
    (hFinish : clock chordFinish = clock' chordFinish) :
    (coefficientView (by exact actualLowerCoefficientSubset G edge hRef upper hUpper a W hLower) u).polygonClass -
        (coefficientView (by exact actualLowerCoefficientSubset G edge hRef upper hUpper a W hLower') v).polygonClass =
      PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
        OriginalLabels Labels (𝟙 (TopCat.of Target)) id
        (by
          intro b z hz
          change z ∈ Labels b
          exact physicalProfile_coefficientLabels_subset
            G edge hRef upper hUpper a hR s W.outgoingProfile b hz)
        (actualCollaredClass W hclock u Support High hLower (fun _ ↦ rfl) -
          actualCollaredClass W hclock' v Support High hLower' (fun _ ↦ rfl)) := by
  rw [actual_coefficientClass_eq_collared_add_endCorrections G edge hRef upper hUpper a W s
      hclock u hLower,
    actual_coefficientClass_eq_collared_add_endCorrections G edge hRef upper hUpper a W s
      hclock' v hLower', map_sub]
  have ho := actualCoefficientCollarEndCorrection_eq_of_slice_readback
    G edge hRef upper hUpper a W s hclock u hLower hclock' v hLower' 0 0
    (fun t ↦ (u.atOutput t).trans (v.atOutput t).symm) hStart
  have hi := actualCoefficientCollarEndCorrection_eq_of_slice_readback
    G edge hRef upper hUpper a W s hclock u hLower hclock' v hLower' 1 1
    (fun t ↦ (u.atInput t).trans (v.atInput t).symm) hFinish
  rw [ho, hi]
  abel

/-- For the same full ordered endpoints and endpoint clocks, equality of
the original coefficient classes is equivalent to equality of the actual
fixed-outgoing-graph collar classes. This uses injectivity on all opcycles,
without a closed-end assumption. -/
theorem actual_coefficientClass_eq_iff_collared_of_endClocks
    {D' : ContinuationData Form} {lo' : CI → Set Target}
    {clock' : CI → ℝ} (hclock' : Continuous clock')
    (v : ContinuationStrip D' lo' (fun _ ↦ High) input output)
    (hLower' : ∀ c, lo' c = Track
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock' c)))
    (hStart : clock chordStart = clock' chordStart)
    (hFinish : clock chordFinish = clock' chordFinish) :
    (coefficientView (low := Low)
      (by exact actualLowerCoefficientSubset G edge hRef upper hUpper a W hLower) u).polygonClass =
        (coefficientView (low := Low)
          (by exact actualLowerCoefficientSubset G edge hRef upper hUpper a W hLower') v).polygonClass ↔
      actualCollaredClass W hclock u Support High hLower (fun _ ↦ rfl) =
        actualCollaredClass W hclock' v Support High hLower' (fun _ ↦ rfl) := by
  have hDiff := actual_coefficientClass_sub_eq_collared_of_endClocks
    G edge hRef upper hUpper a W s hclock u hLower hclock' v hLower' hStart hFinish
  have hInjective := physicalProfile_coefficientClass_injective
    G edge hRef upper hUpper a hR s W.outgoingProfile
    (contDiff_cylindricalTestProfile W.H (W.C + 1)).continuous
  constructor
  · intro h
    apply hInjective
    apply sub_eq_zero.mp
    rw [← map_sub, ← hDiff, h, sub_self]
  · intro h
    apply sub_eq_zero.mp
    rw [hDiff, h, sub_self, map_zero]

/-- The endpoint corrections of one retained nonempty finite chain
telescope using its actual full matching chords and endpoint clocks.
Each component keeps its own datum, clock and original square. -/
theorem actual_coefficientClass_sum_eq_collared_of_matching_endClocks
    (n : ℕ) (data : Fin (n + 1) → ContinuationData Form)
    (lower : Fin (n + 1) → CI → Set Target)
    (inputs outputs : Fin (n + 1) → C(CI, Target))
    (clocks : Fin (n + 1) → CI → ℝ)
    (hClocks : ∀ j, Continuous (clocks j))
    (seq : ∀ j, ContinuationStrip (data j) (lower j) (fun _ ↦ High) (inputs j) (outputs j))
    (hLowerSeq : ∀ j c, lower j c = Track
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clocks j c)))
    (hMatch : ∀ j : Fin n, inputs j.castSucc = outputs j.succ)
    (hClockMatch : ∀ j : Fin n, clocks j.castSucc chordFinish = clocks j.succ chordStart) :
    (∑ j, (coefficientView
      (by exact actualLowerCoefficientSubset G edge hRef upper hUpper a W (hLowerSeq j))
      (seq j)).polygonClass) =
      PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
        OriginalLabels Labels (𝟙 (TopCat.of Target)) id
        (by
          intro b z hz
          change z ∈ Labels b
          exact physicalProfile_coefficientLabels_subset
            G edge hRef upper hUpper a hR s W.outgoingProfile b hz)
        (∑ j, actualCollaredClass W (hClocks j) (seq j) Support High
          (hLowerSeq j) (fun _ ↦ rfl)) +
      actualCoefficientCollarEndCorrection G edge hRef upper hUpper a W s
        (hClocks (Fin.last n)) (seq (Fin.last n)) (hLowerSeq (Fin.last n)) 1 -
      actualCoefficientCollarEndCorrection G edge hRef upper hUpper a W s
        (hClocks 0) (seq 0) (hLowerSeq 0) 0 := by
  let inc := PolygonClass.map (X := TopCat.of Target) (Y := TopCat.of Target)
        OriginalLabels Labels (𝟙 (TopCat.of Target)) id
    (by
      intro b z hz
      change z ∈ Labels b
      exact physicalProfile_coefficientLabels_subset
        G edge hRef upper hUpper a hR s W.outgoingProfile b hz)
  let C (j : Fin (n + 1)) :=
    actualCollaredClass W (hClocks j) (seq j) Support High (hLowerSeq j) (fun _ ↦ rfl)
  let corr (j : Fin (n + 1)) (e : CI) :=
    actualCoefficientCollarEndCorrection G edge hRef upper hUpper a W s
      (hClocks j) (seq j) (hLowerSeq j) e
  have hEnd (j : Fin n) : corr j.castSucc 1 = corr j.succ 0 := by
    exact actualCoefficientCollarEndCorrection_eq_of_slice_readback
      G edge hRef upper hUpper a W s
      (hClocks j.castSucc) (seq j.castSucc) (hLowerSeq j.castSucc)
      (hClocks j.succ) (seq j.succ) (hLowerSeq j.succ) 1 0
      (fun t ↦ ((seq j.castSucc).atInput t).trans
        ((DFunLike.congr_fun (hMatch j) t).trans ((seq j.succ).atOutput t).symm))
      (hClockMatch j)
  have hEndSum : (∑ j : Fin (n + 1), corr j 1) =
      (∑ j : Fin n, corr j.succ 0) + corr (Fin.last n) 1 := by
    rw [Fin.sum_univ_castSucc]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hEnd j
  have hStartSum : (∑ j : Fin (n + 1), corr j 0) =
      corr 0 0 + ∑ j : Fin n, corr j.succ 0 :=
    Fin.sum_univ_succ (fun j ↦ corr j 0)
  have hEach (j : Fin (n + 1)) :
      (coefficientView
        (by exact actualLowerCoefficientSubset G edge hRef upper hUpper a W (hLowerSeq j))
        (seq j)).polygonClass = inc (C j) + corr j 1 - corr j 0 :=
    actual_coefficientClass_eq_collared_add_endCorrections
      G edge hRef upper hUpper a W s (hClocks j) (seq j) (hLowerSeq j)
  change (∑ j, (coefficientView
      (by exact actualLowerCoefficientSubset G edge hRef upper hUpper a W (hLowerSeq j))
      (seq j)).polygonClass) = inc (∑ j, C j) + corr (Fin.last n) 1 - corr 0 0
  simp_rw [hEach]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← map_sum, hEndSum, hStartSum]
  abel

end ActualCoefficientTransport
end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.actual_coefficientClass_eq_collared_add_endCorrections
#print axioms JainFirst.Unconditional.ContinuationLevelClass.actualCoefficientCollarEndCorrection_eq_of_slice_readback
#print axioms JainFirst.Unconditional.ContinuationLevelClass.actual_coefficientClass_sub_eq_collared_of_endClocks

#print axioms JainFirst.Unconditional.ContinuationLevelClass.actual_coefficientClass_eq_iff_collared_of_endClocks
#print axioms JainFirst.Unconditional.ContinuationLevelClass.actual_coefficientClass_sum_eq_collared_of_matching_endClocks
