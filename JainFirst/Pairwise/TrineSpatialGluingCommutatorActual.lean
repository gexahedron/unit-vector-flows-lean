module

public import JainFirst.Pairwise.TrineHeightGluingNonlinearNeck
public import JainFirst.Pairwise.TrineSpatialGluingNonlinearTails
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
public import JainFirst.Pairwise.TrineSpatialGluingCommutatorTails

/-!
# Actual prescribed-height middle commutator convergence

The certified original trine strips provide the opposite-end C¹ limits.
Their common retained inverse-flow frame supplies the compact stationary
family. Both actual middle comparison defects tend uniformly to zero
on the full growing half-neck, with no additional comparison hypothesis.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 160000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "Point" => ℝ × ℝ
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D middle output) (v : Strip D input middle)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (S : StripProductTransport (trineSpatialIndexedMap v.map))
  (ψ : Chart) (eL eR : Fibre ≃L[ℝ] Fibre)

local notation "Φ" => compactChordSplice (trineGluingChordReadout u.map D ψ)
  (trineGluingChordReadout v.map D ψ) eL eR
local notation "J" => triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph
local notation "L" => trineSpatialResidualFeatureMap u.map T
local notation "R" => trineSpatialResidualFeatureMap v.map S

/-- The actual original component strips prove uniform smallness of
both finite stationary defects, including the derivatives of the
nonconstant inverse middle frame. -/
theorem eventually_trineHeight_middleStationaryDefect_small
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (hCertT : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (hCertS : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix)
    (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    (hMiddle : TrineGluingAlignedMiddle D u v T S ψ eL eR) :
    ∀ η > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ Floer.closedStrip, |z.1| ≤ ℓ/2 →
      let q := spatialSpliceMiddleFeature L R ℓ
      let d := compactSpliceStationaryDefect Φ J (q z,fderivWithin ℝ q Floer.closedStrip z)
      ‖d.1‖+‖d.2‖ < η := by
  let a := middle.val chordStart
  obtain ⟨b,hb⟩ := (prescribedHeightChord_bijective D ε hH hε hπ).surjective middle
  have hLabel (t : ChordInterval) : middle.val t = globalArcEndPoint b.1 b.2 := by
    have h := congrArg (fun c : HamiltonianChord D globalTrine globalEquators ↦ c.val t) hb.symm
    simpa only [prescribedHeightChord_apply] using h
  have hMid (t : ChordInterval) : middle.val t = a := (hLabel t).trans (hLabel chordStart).symm
  obtain ⟨γ,hγ,hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  have hDL := hDecay D hH hRound middle output u (γ/2) (half_pos hγ) (half_lt_self hγ)
  have hDR := hDecay D hH hRound input middle v (γ/2) (half_pos hγ) (half_lt_self hγ)
  obtain ⟨l,hl,hlEnd,hlTail⟩ :=
    exists_trineSpatialGluingFeature_C1_limit u T hCertT (half_pos hγ) hDL false hMid
  obtain ⟨r,hr,hrEnd,hrTail⟩ :=
    exists_trineSpatialGluingFeature_C1_limit v S hCertS (half_pos hγ) hDR true hMid
  let M := trineSpatialInverseFlowEquiv D a
  have hEL (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (l t,0) ∈ trineGluingChordReadoutDomain u.map D ψ ∧
      trineGluingChordReadout u.map D ψ (l t,0) = 0 ∧
      (fiberDerivative (trineGluingChordReadout u.map D ψ) (l t,0)).IsInvertible ∧
      (fiberDerivative (trineGluingChordReadout u.map D ψ) (l t,0)).comp eL.toContinuousLinearMap =
        (M t).toContinuousLinearMap := by
    have h := hMiddle ⟨t,ht⟩
    rw [hlEnd ⟨t,ht⟩]
    exact ⟨h.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.1⟩
  have hER (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (r t,0) ∈ trineGluingChordReadoutDomain v.map D ψ ∧
      trineGluingChordReadout v.map D ψ (r t,0) = 0 ∧
      (fiberDerivative (trineGluingChordReadout v.map D ψ) (r t,0)).IsInvertible ∧
      (fiberDerivative (trineGluingChordReadout v.map D ψ) (r t,0)).comp eR.toContinuousLinearMap =
        (M t).toContinuousLinearMap := by
    have h := hMiddle ⟨t,ht⟩
    rw [hrEnd ⟨t,ht⟩]
    exact ⟨h.2.1,h.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
  exact JainFirst.Pairwise.TrineGluing.eventually_compactChordSplice_movingFrame_defect_small
      (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR J
      (isOpen_trineGluingChordReadoutDomain u.map D ψ)
      (isOpen_trineGluingChordReadoutDomain v.map D ψ) ψ.open_target
      (contDiffOn_trineGluingChordReadout u.map D ψ)
      (contDiffOn_trineGluingChordReadout v.map D ψ)
      (contDiffOn_partialChartStructure triangleProductStructure ψ) (hzero ▸ ψ.map_source hx)
      L R (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
      (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth)
      l r hl hr M hEL hER hlTail hrTail

end JainFirst.Pairwise.TrineAmbient
