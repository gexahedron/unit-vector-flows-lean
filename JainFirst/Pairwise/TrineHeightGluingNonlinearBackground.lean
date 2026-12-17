module

public import JainFirst.Pairwise.TrineHeightGluingNonlinearNeck
public import JainFirst.Pairwise.TrineSpatialGluingNonlinearBackground
public import JainFirst.Pairwise.TrineSpatialGluingNonlinearTails
public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateStructure
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Actual uniform middle coefficients for height-strip gluing

The certified original component strips produce the finite coefficient
domain and its nonlinear bounds. The component frame choices remain
available for the construction of the physical splice tube and its inverse.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "Point" => (ℝ × ℝ)
local notation "MiddleJet" => (PairFeatures × (Point →L[ℝ] PairFeatures))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞

local instance : ProperSpace Features := FiniteDimensional.proper ℝ Features
instance trineGluingPairFeatureHom_finiteDimensional :
    FiniteDimensional ℝ (Point →L[ℝ] PairFeatures) := ContinuousLinearMap.finiteDimensional
local instance : ProperSpace (Point →L[ℝ] PairFeatures) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] PairFeatures)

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

/-- A compact range, smooth coefficient domain, and quantitative
nonlinear bound for the literal first-jet middle background. -/
structure TrineGluingMiddleCoefficientData where
  compact : Set MiddleJet
  domain : Set MiddleJet
  radius : ℝ
  bound : ℝ
  compact_isCompact : IsCompact compact
  domain_isOpen : IsOpen domain
  compact_subset : compact ⊆ domain
  radius_pos : 0 < radius
  bound_nonneg : 0 ≤ bound
  principal_smooth : ContDiffOn ℝ ∞ (compactSplicePrincipal Φ J) (domain ×ˢ ball 0 radius)
  lower_smooth : ContDiffOn ℝ ∞ (compactSpliceLowerOrder Φ J) (domain ×ˢ ball 0 radius)
  fibre_lipschitz : ∀ q ∈ compact, ∀ x y : Fibre,
    x ∈ ball 0 (radius/2) → y ∈ ball 0 (radius/2) →
      ‖compactSplicePrincipal Φ J (q,x)-compactSplicePrincipal Φ J (q,y)‖ ≤ bound*‖x-y‖ ∧
      ‖fiberHadamardFactor (compactSpliceLowerOrder Φ J) (q,x)-
        fiberHadamardFactor (compactSpliceLowerOrder Φ J) (q,y)‖ ≤ bound*‖x-y‖
  background_range : ∀ᶠ ℓ : ℝ in atTop,
    closure (range (spatialSpliceMiddleBackground L R ℓ
      (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
      (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth))) ⊆ compact

/-- For fixed actual aligned frames, the original strip decay proves all
uniform middle coefficient hypotheses, including the quadratic bound. -/
theorem exists_trineHeight_middleCoefficientData_of_alignment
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
    Nonempty (TrineGluingMiddleCoefficientData u v T S ψ eL eR) := by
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
  obtain ⟨K,U,ρ,C,hK,hU,hKU,hρ,hC,hG,hF,hLip,hBackground⟩ :=
    TrineGluing.exists_compactChordSplice_movingFrame_coefficientBackground
      (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR J
      (isOpen_trineGluingChordReadoutDomain u.map D ψ)
      (isOpen_trineGluingChordReadoutDomain v.map D ψ) ψ.open_target
      (contDiffOn_trineGluingChordReadout u.map D ψ)
      (contDiffOn_trineGluingChordReadout v.map D ψ)
      (contDiffOn_partialChartStructure triangleProductStructure ψ) (hzero ▸ ψ.map_source hx)
      L R (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
      (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth)
      l r hl hr M hEL hER hlTail hrTail
  exact ⟨{
    compact := K
    domain := U
    radius := ρ
    bound := C
    compact_isCompact := hK
    domain_isOpen := hU
    compact_subset := hKU
    radius_pos := hρ
    bound_nonneg := hC
    principal_smooth := hG
    lower_smooth := hF
    fibre_lipschitz := hLip
    background_range := hBackground }⟩

/-- The alignments and nonlinear middle data are both produced from the
original certified component strips, with the same choices retained. -/
theorem exists_trineHeight_alignedMiddleCoefficientData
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
    (hFrame : partialChartFrame ψ (middle.val chordStart) hx =
      tangentSpaceCastModel I₃ (middle.val chordStart)) :
    ∃ eL eR : Fibre ≃L[ℝ] Fibre, TrineGluingAlignedMiddle D u v T S ψ eL eR ∧
      Nonempty (TrineGluingMiddleCoefficientData u v T S ψ eL eR) := by
  obtain ⟨eL,eR,hMiddle⟩ := exists_trineHeight_middleFibre_alignment ε hε hπ D hH hRound
    input middle output u v T S hCertT hCertS ψ hx hzero hFrame
  exact ⟨eL,eR,hMiddle,exists_trineHeight_middleCoefficientData_of_alignment
    u v T S ψ eL eR ε hε hπ hH hRound hCertT hCertS hx hzero hMiddle⟩

end JainFirst.Pairwise.TrineAmbient
