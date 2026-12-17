module

public import JainFirst.Pairwise.TrineSpatialGluingReadoutEnds
public import JainFirst.Pairwise.TrineHeightDecay
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.TrineSpatialSectionHeightGauge

/-!
# Fixed component changes and the actual common moving middle frame

Both components retain their original physical spatial charts. Their
fixed end-frame changes align the finite chord readouts to the same
inverse Hamiltonian time differential. Certified transport and actual
height-strip decay produce the needed constancy on each compact end face.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞

/-- The two original middle faces have zero readout and actual invertible
Jacobians. Their constant fibre changes give exactly the same moving
middle frame, with its Hamiltonian time dependence preserved. -/
theorem exists_trineHeight_middleFibre_alignment
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (D : StripData trineProductForm)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
    (input middle output : HamiltonianChord D globalTrine globalEquators)
    (u : Strip D middle output) (v : Strip D input middle)
    (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (S : StripProductTransport (trineSpatialIndexedMap v.map))
    (hCertT : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (hCertS : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix)
    (ψ : Chart) (hx : middle.val chordStart ∈ ψ.source)
    (hzero : ψ (middle.val chordStart) = 0)
    (hFrame : partialChartFrame ψ (middle.val chordStart) hx =
      tangentSpaceCastModel I₃ (middle.val chordStart)) :
    ∃ eL eR : Fibre ≃L[ℝ] Fibre, ∀ t : ChordInterval,
      (trineSpatialFeatures u.map T (chordFinish, t), (0 : Fibre)) ∈
        trineGluingChordReadoutDomain u.map D ψ ∧
      (trineSpatialFeatures v.map S (chordStart, t), (0 : Fibre)) ∈
        trineGluingChordReadoutDomain v.map D ψ ∧
      trineGluingChordReadout u.map D ψ (trineSpatialFeatures u.map T (chordFinish, t), 0) = 0 ∧
      trineGluingChordReadout v.map D ψ (trineSpatialFeatures v.map S (chordStart, t), 0) = 0 ∧
      (fiberDerivative (trineGluingChordReadout u.map D ψ)
        (trineSpatialFeatures u.map T (chordFinish, t), 0)).IsInvertible ∧
      (fiberDerivative (trineGluingChordReadout v.map D ψ)
        (trineSpatialFeatures v.map S (chordStart, t), 0)).IsInvertible ∧
      (fiberDerivative (trineGluingChordReadout u.map D ψ)
        (trineSpatialFeatures u.map T (chordFinish, t), 0)).comp eL.toContinuousLinearMap =
          (trineSpatialInverseFlowEquiv D (middle.val chordStart) t).toContinuousLinearMap ∧
      (fiberDerivative (trineGluingChordReadout v.map D ψ)
        (trineSpatialFeatures v.map S (chordStart, t), 0)).comp eR.toContinuousLinearMap =
          (trineSpatialInverseFlowEquiv D (middle.val chordStart) t).toContinuousLinearMap := by
  let a := middle.val chordStart
  obtain ⟨b, hb⟩ := (prescribedHeightChord_bijective D ε hH hε hπ).surjective middle
  have hLabel (t : ChordInterval) : middle.val t = globalArcEndPoint b.1 b.2 := by
    have h := congrArg (fun c : HamiltonianChord D globalTrine globalEquators ↦ c.val t) hb.symm
    simpa only [prescribedHeightChord_apply] using h
  have hMid (t : ChordInterval) : middle.val t = a := (hLabel t).trans (hLabel chordStart).symm
  have hRest (t : ℝ) : chordVectorField D t a = 0 := by
    rw [show a = globalArcEndPoint b.1 b.2 from hLabel chordStart]
    exact trineSpatialHeightChords_rest D ε hH b.1 b.2 t
  have hFix (t : ℝ) : chordFlow D t 0 a = a :=
    timeDependentFlowOf_eq_self_of_forall_eq_zero
      ((chordVectorField_smooth D isSymplectic_trineProductForm.isNondegenerate).of_le (by simp))
      hRest t 0
  have hEndL (t : ChordInterval) : u.map (chordFinish, t) = a := (u.atInput t).trans (hMid t)
  have hEndR (t : ChordInterval) : v.map (chordStart, t) = a := (v.atOutput t).trans (hMid t)
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hDL := hDecay D hH hRound middle output u (γ / 2) (half_pos hγ) (half_lt_self hγ)
  have hDR := hDecay D hH hRound input middle v (γ / 2) (half_pos hγ) (half_lt_self hγ)
  have hRotL := (exists_trineSpatialFeature_end_C1 u T hCertT (half_pos hγ) hDL false hMid).1
  have hRotR := (exists_trineSpatialFeature_end_C1 v S hCertS (half_pos hγ) hDR true hMid).1
  let EL := trineSpatialNativeCenterFrame u.map T (chordFinish, stripTransportMidpoint)
  let ER := trineSpatialNativeCenterFrame v.map S (chordStart, stripTransportMidpoint)
  have hEL (t : ChordInterval) : trineSpatialNativeCenterFrame u.map T (chordFinish, t) = EL :=
    trineSpatialNativeCenterFrame_constantEnd u.map T false _ hRotL t
  have hER (t : ChordInterval) : trineSpatialNativeCenterFrame v.map S (chordStart, t) = ER :=
    trineSpatialNativeCenterFrame_constantEnd v.map S true _ hRotR t
  have hDom (f : C(Square, P)) (R : StripProductTransport (trineSpatialIndexedMap f))
      (q : Square) (ha : f q = a) :
      (trineSpatialFeatures f R q, (0 : Fibre)) ∈ trineGluingChordReadoutDomain f D ψ := by
    refine ⟨?_, ?_⟩
    · change trineSpatialResidualAmbient f (trineSpatialFeatures f R q, 0) ∈
        sphereProductAmbientOpen (Fin 3)
      rw [trineSpatialResidualAmbient_eq_compactTube]
      exact trineSpatialInclusion_mem_ambientOpen _
    · change trineGluingChordReadoutPoint f D (trineSpatialFeatures f R q, 0) ∈ ψ.source
      rw [trineGluingChordReadoutPoint_features, trineSpatialCompactTube_zero, ha, hFix]
      exact hx
  have hZero (f : C(Square, P)) (R : StripProductTransport (trineSpatialIndexedMap f))
      (q : Square) (ha : f q = a) :
      trineGluingChordReadout f D ψ (trineSpatialFeatures f R q, 0) = 0 := by
    change ψ (trineGluingChordReadoutPoint f D (trineSpatialFeatures f R q, 0)) = 0
    rw [trineGluingChordReadoutPoint_features, trineSpatialCompactTube_zero, ha, hFix]
    exact hzero
  refine ⟨EL.symm, ER.symm, fun t ↦ ?_⟩
  have hL := trineGluingChordReadout_fibreDerivative_at_rest u.map T D ψ a hx hFrame hRest
    (chordFinish, t) (hEndL t)
  have hR := trineGluingChordReadout_fibreDerivative_at_rest v.map S D ψ a hx hFrame hRest
    (chordStart, t) (hEndR t)
  rw [hEL] at hL
  rw [hER] at hR
  refine ⟨hDom u.map T _ (hEndL t), hDom v.map S _ (hEndR t),
    hZero u.map T _ (hEndL t), hZero v.map S _ (hEndR t),
    ⟨EL.trans (trineSpatialInverseFlowEquiv D a t), hL.symm⟩,
    ⟨ER.trans (trineSpatialInverseFlowEquiv D a t), hR.symm⟩, ?_, ?_⟩
  · rw [hL]
    apply ContinuousLinearMap.ext
    intro x
    change trineSpatialInverseFlowEquiv D a t (EL (EL.symm x)) =
      trineSpatialInverseFlowEquiv D a t x
    rw [EL.apply_symm_apply]
  · rw [hR]
    apply ContinuousLinearMap.ext
    intro x
    change trineSpatialInverseFlowEquiv D a t (ER (ER.symm x)) =
      trineSpatialInverseFlowEquiv D a t x
    rw [ER.apply_symm_apply]

end JainFirst.Pairwise.TrineAmbient
