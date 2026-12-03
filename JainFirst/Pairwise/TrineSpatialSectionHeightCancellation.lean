module

public import JainFirst.Pairwise.TrineSpatialSectionHeightGauge
public import JainFirst.Pairwise.TrineSpatialResidualRoundEndGauge
public import JainFirst.Native.StripAnalysis.StripEuclideanProductCoordinates
import all JainFirst.NativeInterface.Ends

/-! The exact original zeroth coefficient is cancelled by the literal height end gauge. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "I₁" => stripEuclideanPrincipal 3
local notation "side" out => (ite (out = true) chordStart chordFinish)
local notation "J₀" => triangleProductStructure

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
local notation "P" => trineSpatialIndexedMap u.map

/-- The physical limiting time gauge is a smooth bounded-operator family. -/
theorem contDiff_trineSpatialHeightGaugeEnd
    (a : TrineProduct) (out : Bool) (hRest : ∀ t, chordVectorField D t a = 0) :
    ContDiff ℝ ∞ (fun t ↦ (trineSpatialHeightGaugeEnd D u.map T a out t).toContinuousLinearMap) := by
  let C := trineSpatialNativeCenterFrame u.map T (side out,stripTransportMidpoint)
  change ContDiff ℝ ∞ (fun t ↦ (trineSpatialRoundPointCoordinates a).toContinuousLinearMap.comp
    ((trineSpatialInverseFlowEquiv D a t).toContinuousLinearMap.comp C.toContinuousLinearMap))
  exact contDiff_const.clm_comp ((contDiff_trineSpatialInverseFlowEquiv D a hRest).clm_comp contDiff_const)

/-- At the literal resting chord, the whole smooth prescribed-height
end path cancels the exact native limiting potential. -/
theorem trineSpatialHeightGaugeEnd_cancels_potential
    (ε : ℝ) (hHeight : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hCert : ∀ i, SphereStripCertifiedTails (stripSphereCoordinate P i) (T.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ) (hDecay : ExponentialChordAsymptotics D u γ)
    (out : Bool) (k : Bool × Bool)
    (ha : ∀ t, (if out then output else input).val t = globalArcEndPoint k.1 k.2)
    (hJ : ∀ (t : ℝ) (_ : t ∈ Ioo (0 : ℝ) 1) (v : TangentSpace I₃ (globalArcEndPoint k.1 k.2)),
      D.complexStructure.tangentEndomorphism (t, globalArcEndPoint k.1 k.2) v = J₀ (globalArcEndPoint k.1 k.2) v)
    (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    let a := globalArcEndPoint k.1 k.2
    let Z := (trineSpatialResidualLinearCoefficients u.map D (trineSpatialResidualLimitJet u.map T out t)).2
    (trineSpatialHeightGaugeEnd D u.map T a out t).toContinuousLinearMap.comp Z =
      (stripEuclideanPrincipal 3).comp (fderiv ℝ (fun r ↦ (trineSpatialHeightGaugeEnd D u.map T a out r).toContinuousLinearMap) t 1) := by
  intro a Z
  let m := T.matrixMap (side out,stripTransportMidpoint)
  let q := (side out,chordParameter t)
  let C : Fibre ≃L[ℝ] Fibre := trineSpatialCenterFrame u.map T q
  let R := trineSpatialRoundPointCoordinates a
  have hm : ∀ r, T.matrixMap (side out,r) = m := by
    have hh := (exists_trineSpatialFeature_end_C1 u T hCert hγ hDecay out ha).1
    cases out <;> exact hh
  have hbase (r : ChordInterval) : u.map (side out,r) = a := by
    cases out
    · exact (u.atInput r).trans (ha r)
    · exact (u.atOutput r).trans (ha r)
  have hr (r : ℝ) : chordVectorField D r a = 0 :=
    trineSpatialHeightChords_rest D ε hHeight k.1 k.2 r
  have hc : trineSpatialNativeCenterFrame u.map T (side out,stripTransportMidpoint) = C :=
    calc
      _ = trineSpatialNativeCenterFrame u.map T q :=
        (trineSpatialNativeCenterFrame_constantEnd u.map T out m hm (chordParameter t)).symm
      _ = C := by
        apply ContinuousLinearEquiv.ext
        funext v
        rfl
  have hEq : (fun r ↦ (trineSpatialHeightGaugeEnd D u.map T a out r).toContinuousLinearMap) = trineSpatialRoundEndGauge D a C R := by
    funext r
    apply ContinuousLinearMap.ext
    intro v
    change R (trineSpatialInverseFlowEquiv D a r
      (trineSpatialNativeCenterFrame u.map T (side out,stripTransportMidpoint) v)) = _
    rw [trineSpatialInverseFlowEquiv_apply D a hr, hc]
    rfl
  have hComm (v : Fibre) : (mfderiv I₃ I₃ (chordFlow D t 0) a) (J₀ a v) =
      J₀ a ((mfderiv I₃ I₃ (chordFlow D t 0) a) v) := by
    have hh := trineSpatialInverseFlowEquiv_complex D ε hHeight a hr t v
    rw [trineSpatialInverseFlowEquiv_apply D a hr, trineSpatialInverseFlowEquiv_apply D a hr] at hh
    exact hh
  apply ContinuousLinearMap.ext
  intro v
  change (trineSpatialHeightGaugeEnd D u.map T a out t) (Z v) = I₁ (fderiv ℝ (fun r ↦ (trineSpatialHeightGaugeEnd D u.map T a out r).toContinuousLinearMap) t 1 v)
  have hh := trineSpatialResidualPotential_cancel_inverseFlow u.map T D out a m
    hbase hm t ht hr (hJ t ht) R (trineSpatialRoundPointCoordinates_complex a) hComm v
  change (fun r ↦ (trineSpatialHeightGaugeEnd D u.map T a out r).toContinuousLinearMap) t (Z v) = _
  rw [hEq]
  change trineSpatialRoundEndGauge D a C R t (Z v) =
    (AlmostComplexStructure.ofComplexModule H) (deriv (trineSpatialRoundEndGauge D a C R) t v)
  rw [AlmostComplexStructure.ofComplexModule_apply]
  exact hh

end JainFirst.Pairwise.TrineAmbient
