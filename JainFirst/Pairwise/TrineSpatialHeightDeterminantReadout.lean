module

public import JainFirst.Pairwise.TrineSpatialChordEndNormalization
public import JainFirst.Pairwise.TrineSpatialMaslovCommonFrames
public import JainFirst.Pairwise.TrineSpatialIndexModelGaugePair
import all JainFirst.Pairwise.TrineSpatialIndexProjectionAttachment
import all JainFirst.Pairwise.TrineSpatialIndexHeightNativePair
import all JainFirst.Floer.Strip

/-!
# Actual extending determinant frames for the prescribed height

The physical model readout of an actual strip determines its continuous
symplectic tangent readout, canonical homotopy to the round structure,
and a nonzero extending squared-determinant frame. A single supplied
Euclidean symplectic form is used throughout. The resulting gauges and
determinant frames agree on the whole of every matched actual chord face,
including faces at different ends of different strips and data.
-/

@[expose] public noncomputable section

open Bundle Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "F" => Fin 3 → ℂ
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)

/-- The literal physical tangent readout corresponding to the model frame. -/
abbrev TrineSpatialHeightModelReadout.nativeReadout (q : Q) :
    TangentSpace I₃ (u.map q) ≃L[ℝ] H :=
  trineSpatialIndexNativeNormalizedFrame u.map T R.frame q

/-- Continuity uses the original actual center frame, where the model
readout is exactly recovered. -/
theorem TrineSpatialHeightModelReadout.nativeReadout_continuous :
    Continuous fun q ↦ (R.nativeReadout q).toContinuousLinearMap.comp
      (trineSpatialCenterFrame u.map T q).toContinuousLinearMap := by
  change Continuous fun q ↦
    (trineMaslovSpatialReadout u.map T R.nativeReadout q).toContinuousLinearMap
  simpa only [TrineSpatialHeightModelReadout.nativeReadout,
    trineMaslovSpatialReadout_nativeNormalizedFrame] using R.continuous

variable (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)

include hform in
/-- The original model area identity gives the physical tangent identity
for the supplied common symplectic form. -/
theorem TrineSpatialHeightModelReadout.nativeReadout_area (q : Q)
    (v w : TangentSpace I₃ (u.map q)) :
    form (R.nativeReadout q v) (R.nativeReadout q w) = trineProductForm.eval₂ (u.map q) v w :=
  trineSpatialIndexNativeNormalizedFrame_area_of_model u.map T R.frame form hform R.area q v w

/-- The actual canonical homotopy from the physical structure to the
round product structure, with the supplied common form. -/
def TrineSpatialHeightModelReadout.roundGauge : I × Q → H ≃L[ℝ] H :=
  trineMaslovRoundGauge u.map T R.nativeReadout R.nativeReadout_continuous
    form hform (R.nativeReadout_area form hform)

theorem TrineSpatialHeightModelReadout.roundGauge_continuous :
    Continuous fun z ↦ (R.roundGauge form hform z : H →L[ℝ] H) :=
  continuous_trineMaslovRoundGauge u.map T R.nativeReadout R.nativeReadout_continuous
    form hform (R.nativeReadout_area form hform)

theorem TrineSpatialHeightModelReadout.roundGauge_area (z : I × Q) (v w : H) :
    form (R.roundGauge form hform z v) (R.roundGauge form hform z w) = form v w :=
  trineMaslovRoundGauge_area u.map T R.nativeReadout R.nativeReadout_continuous
    form hform (R.nativeReadout_area form hform) z v w

theorem TrineSpatialHeightModelReadout.roundGauge_zero (q : Q) :
    R.roundGauge form hform (0, q) = ContinuousLinearEquiv.refl ℝ H :=
  trineMaslovRoundGauge_zero u.map T R.nativeReadout R.nativeReadout_continuous
    form hform (R.nativeReadout_area form hform) q

/-- The extending complex frame in the original indexed block tangent bundle. -/
def TrineSpatialHeightModelReadout.roundComplexFrame : Q → F ≃L[ℂ] F :=
  trineMaslovRoundComplexFrame u.map T R.nativeReadout R.nativeReadout_continuous
    form hform (R.nativeReadout_area form hform)

theorem TrineSpatialHeightModelReadout.roundComplexFrame_continuous :
    Continuous fun z : Q × F ↦
      (⟨trineSpatialIndexedMap u.map z.1, R.roundComplexFrame form hform z.1 z.2⟩ :
        blockComplexTangentCore.TotalSpace) :=
  continuous_trineMaslovRoundComplexFrame_totalSpace u.map T R.nativeReadout
    R.nativeReadout_continuous form hform (R.nativeReadout_area form hform)

/-- The genuine continuous squared-determinant frame over the whole
compactified actual strip. -/
def TrineSpatialHeightModelReadout.roundDeterminantFrame :
    C(Q, (squaredDeterminantCore blockComplexTangentCore).TotalSpace) :=
  squaredDeterminantFrame blockComplexTangentCore (trineSpatialIndexedMap u.map)
    (R.roundComplexFrame form hform) (R.roundComplexFrame_continuous form hform)

@[simp] theorem TrineSpatialHeightModelReadout.roundDeterminantFrame_proj (q : Q) :
    (R.roundDeterminantFrame form hform q).proj = trineSpatialIndexedMap u.map q := rfl

theorem TrineSpatialHeightModelReadout.roundDeterminantFrame_ne_zero (q : Q) :
    (R.roundDeterminantFrame form hform q).2 ≠ 0 :=
  squaredDeterminantFrameVector_ne_zero blockComplexTangentCore (trineSpatialIndexedMap u.map)
    (R.roundComplexFrame form hform) q

/-- The actual finite analytic boundary plane becomes the literal block
support tangent plane in this same extending frame. -/
theorem TrineSpatialHeightModelReadout.roundComplexFrame_map_plane (b : Bool) (s : ℝ) :
    let q := trineSpatialEdge b s
    (((R.planes b s).map (R.roundGauge form hform (1, q)).toLinearMap).map
      (trineMaslovComplexModel.toLinearMap.restrictScalars ℝ)).map
        ((R.roundComplexFrame form hform q).toLinearMap.restrictScalars ℝ) =
      trineMaslovBlockComplexPlane (!b) ⟨trineSpatialIndexedMap u.map q,
        (trineMaslovToIndexed_mem b _).mpr (trineMaslovStripSupport u b (stripParameter s))⟩ :=
  trineMaslovRoundComplexFrame_map_plane u.map T R.nativeReadout (trineMaslovStripSupport u)
    R.nativeReadout_continuous form hform (R.nativeReadout_area form hform) b s

variable {D' : StripData trineProductForm}
  {input' output' : HamiltonianChord D' globalTrine globalEquators}
  {v : Strip D' input' output'} {S : StripProductTransport (trineSpatialIndexedMap v.map)}
  {l : Bool → Bool × Bool} (R' : TrineSpatialHeightModelReadout v S l)

/-- Actual end identifications give equality of the physical base points
at any two faces carrying the same chord label. -/
theorem trineHeight_strip_end_points_eq
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (ha' : ∀ (out : Bool) t, (if out then output' else input').val t =
      globalArcEndPoint (l out).1 (l out).2)
    (out out' : Bool) (hkl : k out = l out') (t : I) :
    u.map (side out, t) = v.map (side out', t) := by
  have hU : u.map (side out, t) = globalArcEndPoint (k out).1 (k out).2 := by
    cases out
    · exact (u.atInput t).trans (ha false t)
    · exact (u.atOutput t).trans (ha true t)
  have hV : v.map (side out', t) = globalArcEndPoint (l out').1 (l out').2 := by
    cases out'
    · exact (v.atInput t).trans (ha' false t)
    · exact (v.atOutput t).trans (ha' true t)
  rw [hU, hV, hkl]

/-- All intermediate gauges agree on the whole of a shared actual chord,
even when it is a different end of a strip for a different compatible datum. -/
theorem TrineSpatialHeightModelReadout.roundGauge_eq_at_matched_ends
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hH' : ∀ t p, D'.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (ha' : ∀ (out : Bool) t, (if out then output' else input').val t =
      globalArcEndPoint (l out).1 (l out).2)
    (out out' : Bool) (hkl : k out = l out') (τ t : I) :
    R.roundGauge form hform (τ, (side out, t)) =
      R'.roundGauge form hform (τ, (side out', t)) :=
  trineMaslovRoundGauge_eq u.map v.map R.nativeReadout R'.nativeReadout T S
    R.nativeReadout_continuous R'.nativeReadout_continuous form hform
    (R.nativeReadout_area form hform) (R'.nativeReadout_area form hform)
    τ (side out, t) (side out', t) (trineHeight_strip_end_points_eq ha ha' out out' hkl t)
    (R.endReadout_eq_of_prescribedHeight R' ε hH hH' out out' hkl t)

/-- The actual extending complex frames coincide at arbitrary paired
points of a shared full chord face. -/
theorem TrineSpatialHeightModelReadout.roundComplexFrame_eq_at_matched_ends
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hH' : ∀ t p, D'.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (ha' : ∀ (out : Bool) t, (if out then output' else input').val t =
      globalArcEndPoint (l out).1 (l out).2)
    (out out' : Bool) (hkl : k out = l out') (t : I) :
    R.roundComplexFrame form hform (side out, t) =
      R'.roundComplexFrame form hform (side out', t) :=
  trineMaslovRoundComplexFrame_eq u.map v.map R.nativeReadout R'.nativeReadout T S
    R.nativeReadout_continuous R'.nativeReadout_continuous form hform
    (R.nativeReadout_area form hform) (R'.nativeReadout_area form hform)
    (side out, t) (side out', t) (trineHeight_strip_end_points_eq ha ha' out out' hkl t)
    (R.endReadout_eq_of_prescribedHeight R' ε hH hH' out out' hkl t)

/-- The actual nonzero determinant frames agree in the total space on
every matched full chord face, including their literal base points. -/
theorem TrineSpatialHeightModelReadout.roundDeterminantFrame_eq_at_matched_ends
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hH' : ∀ t p, D'.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (ha' : ∀ (out : Bool) t, (if out then output' else input').val t =
      globalArcEndPoint (l out).1 (l out).2)
    (out out' : Bool) (hkl : k out = l out') (t : I) :
    R.roundDeterminantFrame form hform (side out, t) =
      R'.roundDeterminantFrame form hform (side out', t) :=
  trineMaslovRoundDeterminantFrame_eq u.map v.map R.nativeReadout R'.nativeReadout T S
    R.nativeReadout_continuous R'.nativeReadout_continuous form hform
    (R.nativeReadout_area form hform) (R'.nativeReadout_area form hform)
    (side out, t) (side out', t) (trineHeight_strip_end_points_eq ha ha' out out' hkl t)
    (R.endReadout_eq_of_prescribedHeight R' ε hH hH' out out' hkl t)

/-- Canonical labels agree whenever the original full chord maps agree,
also across compatible data with the same prescribed Hamiltonian. -/
theorem trineHeightEndLabels_eq_of_chord_map_eq
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hH' : ∀ t p, D'.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (out out' : Bool)
    (hChord : (if out then output else input).val = (if out' then output' else input').val) :
    trineHeightEndLabels ε hε hπ hH input output out =
      trineHeightEndLabels ε hε hπ hH' input' output' out' := by
  apply globalArcEndPoint_injective
  exact (trineHeightEndLabels_apply ε hε hπ hH input output out (0 : I)).symm.trans
    ((DFunLike.congr_fun hChord (0 : I)).trans
      (trineHeightEndLabels_apply ε hε hπ hH' input' output' out' (0 : I)))

/-- For the actual canonical end labels, the complete gauge, extending
complex frame and nonzero determinant frame agree on any common original
chord. The four-chord classification supplies both end identifications;
no separate physical readout or endpoint-identification premise is needed. -/
theorem trineHeight_roundReadouts_eq_on_common_chord
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hH' : ∀ t p, D'.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (R : TrineSpatialHeightModelReadout u T (trineHeightEndLabels ε hε hπ hH input output))
    (R' : TrineSpatialHeightModelReadout v S (trineHeightEndLabels ε hε hπ hH' input' output'))
    (out out' : Bool)
    (hChord : (if out then output else input).val = (if out' then output' else input').val) :
    (∀ τ t : I, R.roundGauge form hform (τ, (side out, t)) =
      R'.roundGauge form hform (τ, (side out', t))) ∧
    (∀ t : I, R.roundComplexFrame form hform (side out, t) =
      R'.roundComplexFrame form hform (side out', t)) ∧
    (∀ t : I, R.roundDeterminantFrame form hform (side out, t) =
      R'.roundDeterminantFrame form hform (side out', t)) := by
  have hkl := trineHeightEndLabels_eq_of_chord_map_eq ε hε hπ hH hH' out out' hChord
  have ha := trineHeightEndLabels_apply ε hε hπ hH input output
  have ha' := trineHeightEndLabels_apply ε hε hπ hH' input' output'
  exact ⟨fun τ t ↦ R.roundGauge_eq_at_matched_ends form hform R' ε hH hH' ha ha' out out' hkl τ t,
    fun t ↦ R.roundComplexFrame_eq_at_matched_ends form hform R' ε hH hH' ha ha' out out' hkl t,
    fun t ↦ R.roundDeterminantFrame_eq_at_matched_ends form hform R' ε hH hH' ha ha' out out' hkl t⟩

end JainFirst.Pairwise.TrineAmbient
