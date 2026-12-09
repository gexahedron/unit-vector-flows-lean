module

public import JainFirst.Pairwise.TrineSpatialIndexHeightNativePair
import all JainFirst.Pairwise.TrineSpatialIndexHeightNativePair
import all JainFirst.Pairwise.TrineSpatialIndexProjectionAttachment
import all JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
import Mathlib.Data.Finset.Lattice.Fold

/-!
# One weight interval for the complete first-height strip family

The normalized inverse end operators depend only on the ordered physical
chords. The strip-dependent spatial transports cancel in the prescribed
inverse-flow readout. A finite minimum can therefore be chosen before any
strip, without a uniform bound on the number or energy of the strips.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Square" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "side" out:max => (ite (out = true) chordStart chordFinish : ChordInterval)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "J₀" => triangleProductStructure
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}

/-- The selected model gauge induces the literal inverse-flow readout of
native tangent vectors; the auxiliary spatial transport cancels. -/
theorem TrineSpatialHeightModelReadout.native_endFormula
    {u : Strip D input output} {T : StripProductTransport (trineSpatialIndexedMap u.map)}
    {k : Bool → Bool × Bool} (R : TrineSpatialHeightModelReadout u T k)
    (out : Bool) (t : I) (v : Fibre) :
    trineSpatialIndexNativeNormalizedFrame u.map T R.frame (side out, t) v =
      trineSpatialRoundPointCoordinates (globalArcEndPoint (k out).1 (k out).2)
        (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0)
          (globalArcEndPoint (k out).1 (k out).2) v) := by
  change R.frame (side out, t) ((trineSpatialCenterFrame u.map T (side out, t)).symm v) = _
  rw [R.endFormula, ContinuousLinearEquiv.apply_symm_apply]

/-- Every physical height strip has a normalized smooth readout with the
prescribed complete end faces and full-width plateaux. -/
theorem exists_trineSpatial_heightReadout
    (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (ε : ℝ) (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (k : Bool → Bool × Bool)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w = J₀ p w)
    (hCert : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ) :
    Nonempty (TrineSpatialHeightModelReadout u T k) := by
  obtain ⟨G, hGc, hGs, hGi, hGω, hE, hT⟩ :=
    exists_trineSpatial_heightNormalizedGauge u T ε hH hCert hγ hDecay k ha hRound
  exact ⟨⟨G, hGc, hGs, hGi, hGω, hE, hT⟩⟩

/-- Same-ended actual strips have identical normalized limiting planes,
regardless of their selected certified spatial transports. -/
theorem TrineSpatialHeightModelReadout.limitPlanes_eq
    {u v : Strip D input output}
    {T : StripProductTransport (trineSpatialIndexedMap u.map)}
    {S : StripProductTransport (trineSpatialIndexedMap v.map)}
    {k : Bool → Bool × Bool}
    (R : TrineSpatialHeightModelReadout u T k) (R' : TrineSpatialHeightModelReadout v S k)
    (out j : Bool) :
    trineSpatialIndexNormalizedLimitPlanes u.map T
      (trineSpatialIndexNativeNormalizedFrame u.map T R.frame) (trineMaslovStripSupport u) out j =
    trineSpatialIndexNormalizedLimitPlanes v.map S
      (trineSpatialIndexNativeNormalizedFrame v.map S R'.frame) (trineMaslovStripSupport v) out j := by
  apply trineSpatialIndexNormalizedLimitPlanes_eq_of_commonReadout u v T S
  intro out t w
  rw [R.native_endFormula, R'.native_endFormula]

/-- For any fixed ordered height chords the end inverse interval is chosen
before the actual strip and before its normalized readout. -/
theorem exists_trineSpatial_heightPair_uniformEndGap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (k : Bool → Bool × Bool)
    (ha : ∀ (out : Bool) t, (if out then output else input).val t =
      globalArcEndPoint (k out).1 (k out).2)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ (u : Strip D input output)
      (T : StripProductTransport (trineSpatialIndexedMap u.map))
      (R : TrineSpatialHeightModelReadout u T k),
      let Q := trineSpatialIndexNormalizedLimitPlanes u.map T
        (trineSpatialIndexNativeNormalizedFrame u.map T R.frame) (trineMaslovStripSupport u)
      (∀ out, Disjoint (Q out false) (Q out true)) ∧
      ∀ (out : Bool) (η : ℝ), |η| < κ →
        (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ Q out j) 4).IsInvertible := by
  classical
  by_cases h : Nonempty (Strip D input output)
  · let v := h.some
    have hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iπ ∞
        (stripMap (trineSpatialIndexedMap v.map)) Floer.closedStrip :=
      contMDiff_toPi.comp_contMDiffOn v.smooth
    obtain ⟨S, hS⟩ := exists_stripProductTransport_certified (trineSpatialIndexedMap v.map) hv
    obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
    have hg : 0 < γ / 2 := by linarith
    have hg' : γ / 2 < γ := by linarith
    obtain ⟨R'⟩ := exists_trineSpatial_heightReadout v S ε hH k ha hRound hS hg
      (hDecay D hH hRound input output v _ hg hg')
    let A := trineSpatialIndexNativeNormalizedFrame v.map S R'.frame
    let form := trineSpatialEuclideanForm v.map S D
    have hform := trineSpatialEuclideanForm_apply v.map S D
    have hArea := trineSpatialIndexNativeNormalizedFrame_area_of_model v.map S R'.frame
      form hform R'.area
    have hEnd (out : Bool) (t : I) (w : Fibre) : A (side out,t) w =
        trineSpatialRoundPointCoordinates (globalArcEndPoint (k out).1 (k out).2)
          (mfderiv I₃ I₃ (chordFlow D (t : ℝ) 0) ((if out then output else input).val t) w) := by
      rw [ha]
      exact R'.native_endFormula out t w
    obtain ⟨hTrans, κ, hκ, hInv⟩ := exists_trineSpatial_indexLimitPlanes_smallWeight_invertible v S A
      (prescribedHeight_nativeNondegenerate D ε hH hε hπ)
      (fun out ↦ trineSpatialRoundPointCoordinates (globalArcEndPoint (k out).1 (k out).2))
      hEnd form hform hArea
    refine ⟨κ, hκ, fun u T R ↦ ?_⟩
    have he := R.limitPlanes_eq R'
    refine ⟨fun out ↦ ?_, fun out η hη ↦ ?_⟩
    · rw [he out false, he out true]
      exact hTrans out
    · have he' : (fun j (_ : ℝ) ↦ trineSpatialIndexNormalizedLimitPlanes u.map T
          (trineSpatialIndexNativeNormalizedFrame u.map T R.frame) (trineMaslovStripSupport u) out j) =
          (fun j (_ : ℝ) ↦ trineSpatialIndexNormalizedLimitPlanes v.map S A
            (trineMaslovStripSupport v) out j) := by
        funext j s
        exact he out j
      rw [he']
      exact hInv out η hη
  · exact ⟨1, zero_lt_one, fun u _ _ ↦ (h ⟨u⟩).elim⟩

/-- The prescribed labels of both ordered chord ends, independently of any
incident solution or spatial transport. -/
def trineHeightEndLabels (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (input output : HamiltonianChord D globalTrine globalEquators) (out : Bool) : Bool × Bool :=
  (prescribedHeightChordEquiv D ε hH hε hπ).symm (if out then output else input)

/-- The four-chord classification gives the literal endpoint value. -/
theorem trineHeightEndLabels_apply (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (input output : HamiltonianChord D globalTrine globalEquators) (out : Bool) (t : I) :
    (if out then output else input).val t =
      globalArcEndPoint (trineHeightEndLabels ε hε hπ hH input output out).1
        (trineHeightEndLabels ε hε hπ hH input output out).2 := by
  let e := prescribedHeightChordEquiv D ε hH hε hπ
  have h := congrArg (fun c : HamiltonianChord D globalTrine globalEquators ↦ c.val t)
    (e.apply_symm_apply (if out then output else input))
  change (prescribedHeightChord D ε hH
    (trineHeightEndLabels ε hε hπ hH input output out).1
    (trineHeightEndLabels ε hε hπ hH input output out).2).val t = _ at h
  simpa only [prescribedHeightChord_apply] using h.symm

/-- One positive interval works for every ordered pair of the four physical
height chords, every actual strip, and every normalized readout with the
specified end formula. No total-strip finiteness is used. -/
theorem exists_trineSpatial_height_uniformEndGap
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ (input output : HamiltonianChord D globalTrine globalEquators)
      (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
      (R : TrineSpatialHeightModelReadout u T (trineHeightEndLabels ε hε hπ hH input output)),
      let Q := trineSpatialIndexNormalizedLimitPlanes u.map T
        (trineSpatialIndexNativeNormalizedFrame u.map T R.frame) (trineMaslovStripSupport u)
      (∀ out, Disjoint (Q out false) (Q out true)) ∧
      ∀ (out : Bool) (η : ℝ), |η| < κ →
        (stripConstantPrincipal (stripEuclideanPrincipal 3) η (fun j _ ↦ Q out j) 4).IsInvertible := by
  classical
  let Ch := HamiltonianChord D globalTrine globalEquators
  let e := prescribedHeightChordEquiv D ε hH hε hπ
  let : Fintype Ch := Fintype.ofEquiv (Bool × Bool) e
  let : Nonempty Ch := ⟨e (false, false)⟩
  choose κ hκ hInv using fun input output : Ch ↦
    exists_trineSpatial_heightPair_uniformEndGap ε hε hπ hH
      (trineHeightEndLabels ε hε hπ hH input output)
      (trineHeightEndLabels_apply ε hε hπ hH input output) hRound
  let K := (Finset.univ : Finset (Ch × Ch)).inf' Finset.univ_nonempty (fun p ↦ κ p.1 p.2)
  have hK : 0 < K := (Finset.lt_inf'_iff _).mpr (fun p _ ↦ hκ p.1 p.2)
  refine ⟨K, hK, fun input output u T R ↦ ?_⟩
  obtain ⟨hT, hI⟩ := hInv input output u T R
  refine ⟨hT, fun out η hη ↦ hI out η ?_⟩
  exact hη.trans_le (Finset.inf'_le _ (Finset.mem_univ (input,output)))

end JainFirst.Pairwise.TrineAmbient
