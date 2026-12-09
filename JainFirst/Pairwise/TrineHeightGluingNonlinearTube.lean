module

public import JainFirst.Pairwise.TrineHeightGluingNonlinearData
public import JainFirst.Pairwise.TrineSpatialGluingNonlinearEquation
public import JainFirst.Pairwise.TrineHeightGluingPatchTube
public import JainFirst.Pairwise.TrineHeightGluingTails
import all JainFirst.Pairwise.TrineSpatialResidualDomain

/-!
# Actual physical splice tubes with one uniform nonlinear equation

The original component charts determine the aligned frames, a common
nonlinear coefficient domain, and the physical tubes. The coefficient
identity is derived on the complete displacement ball of every sufficiently
long tube, with all witnesses retained for the linear and Newton steps.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6900000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Features" => TrineSpatialFeatures
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hω" => isSymplectic_trineProductForm
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "time" b => (ite (b = true) (1 : ℝ) 0)

local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D middle output} {v : Strip D input middle}
  {T : StripProductTransport (trineSpatialIndexedMap u.map)}
  {S : StripProductTransport (trineSpatialIndexedMap v.map)}
  {δ : ℝ} (L : TrineSpatialGluingComponent u T δ) (R : TrineSpatialGluingComponent v S δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre) (eL eR : Fibre ≃L[ℝ] Fibre)
  (N : TrineGluingMiddleCoefficientData u v T S ψ eL eR)
  (A : TrineGluingWholeCoefficientData L R ψ eL eR N)

local notation "G" => trineSpatialGluingWholePrincipal u.map v.map D ψ eL eR
local notation "F" => trineSpatialGluingWholeResidual u.map v.map D ψ eL eR
local notation "Φ" => compactChordSplice
  (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR
local notation "middleFeature" => spatialSpliceMiddleFeature
  (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S)
local notation "wholeBackground" => trineSpatialGluingWholeBackground u v T S L.background R.background
local notation "tracePlanes" => chordSplicedPlanes D hσ ψ L.tube R.tube eL eR B
local notation "middleFrame" => chordSplicedFibreJacobian D hσ ψ L.tube R.tube eL eR
local notation "preglueCoordinate" => chordSplicedCoordinate D hσ ψ L.tube R.tube eL eR

/-- One actual neck, carrying the same uniform finite equation, its
literal physical tube, and the original nonlinear boundary traces. -/
structure TrineGluingNonlinearTubeData (r : ℝ) (W : Set PairFeatures) (rChart ℓ : ℝ) where
  tube : SpatialStripTube I₃ (M := P) δ (tracePlanes ℓ)
  radius_eq : tube.radius = r
  radius_cap : tube.radius ≤ A.radius
  compact_literal : tube.compactTube = chordFlowSplicedCompactTube D hσ ψ L.tube R.tube eL eR ℓ
  literal : EqOn tube.tube (chordFlowSplicedTube D hσ ψ L.tube R.tube eL eR ℓ) (Floer.closedStrip ×ˢ univ)
  map_zero : EqOn (stripMap (tube.map 0)) (chordFlowChartPreglue D hω u v ψ ℓ) Floer.closedStrip
  middle : ∀ z ∈ Floer.closedStrip, |z.1| ≤ ℓ/2 → ∀ x ∈ ball (0 : Fibre) r,
    middleFeature ℓ z ∈ W ∧ Φ (middleFeature ℓ z,x) = preglueCoordinate ℓ z x ∧ preglueCoordinate ℓ z x ∈ ball 0 rChart ∧
      tube.tube (z,x) = chordFlowChartTube D ψ (z.2,preglueCoordinate ℓ z x) ∧
      (fderiv ℝ (preglueCoordinate ℓ z) x).IsInvertible
  frame_smooth : ContDiffOn ℝ ∞ (middleFrame ℓ) ({z : Point | |z.1| ≤ ℓ/2} ∩ Floer.closedStrip)
  frame_literal : ∀ z ∈ Floer.closedStrip, |z.1| ≤ ℓ/2 →
    middleFrame ℓ z = fiberDerivative Φ (middleFeature ℓ z,0) ∧ (middleFrame ℓ z).IsInvertible
  middle_planes : ∀ side : Bool, ∀ s : ℝ, |s| ≤ ℓ/2 →
    tracePlanes ℓ side s = (B side).comap (middleFrame ℓ (s,time side)).toLinearMap
  traces : ∀ side : Bool, ∀ s : ℝ, ∀ x ∈ ball (0 : Fibre) r,
    x ∈ tracePlanes ℓ side s → tube.tube ((s,time side),x) ∈ stripLabels globalTrine globalEquators side
  principal_smooth : ContDiffOn ℝ ∞ G (A.domain ×ˢ ball 0 tube.radius)
  residual_smooth : ContDiffOn ℝ ∞ F (A.domain ×ˢ ball 0 tube.radius)
  background_compact : closure (range (wholeBackground ℓ)) ⊆ A.compact
  background_mem : wholeBackground ℓ ∈ boundedCompositionDomain A.domain
  background_smooth : ContDiffOn ℝ ∞ (wholeBackground ℓ : Point → Whole) openStrip
  coefficients_exact : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : Fibre) tube.radius,
    G (wholeBackground ℓ z,x) = tube.pairPrincipalInFrame D z x ∧
      F (wholeBackground ℓ z,x) = tube.pairZerothResidualInFrame D z x

/-- Certified original strips produce one fixed finite nonlinear model
and actual physical tubes for all sufficiently large neck parameters. -/
theorem exists_trineHeight_nonlinearSpliceTubes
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
    (hδ : 0 ≤ δ)
    (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    (hFrame : partialChartFrame ψ (middle.val chordStart) hx =
      tangentSpaceCastModel I₃ (middle.val chordStart))
    (hLower : ψ.toOpenPartialHomeomorph.IsImage globalTrine (B false))
    (hUpper : ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) (B true)) :
    ∃ eL eR : Fibre ≃L[ℝ] Fibre, TrineGluingAlignedMiddle D u v T S ψ eL eR ∧
      ∃ (N : TrineGluingMiddleCoefficientData u v T S ψ eL eR)
        (A : TrineGluingWholeCoefficientData L R ψ eL eR N)
        (r : ℝ) (W : Set PairFeatures) (rChart : ℝ),
        0 < r ∧ r ≤ A.radius ∧ IsOpen W ∧ 0 < rChart ∧ closedBall (0 : Fibre) rChart ⊆ ψ.target ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Fibre) rChart, ∀ w : Fibre,
          chordFlowPulledStructure D hσ (ψ.symm y) t w =
            triangleProductStructure.toEndomorphism (ψ.symm y) w) ∧
        ContDiffOn ℝ ∞ (compactChordSplice
          (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR)
          (W ×ˢ ball 0 r) ∧
        (∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
          (trineSpatialFeatures u.map T (chordFinish,t),trineSpatialFeatures v.map S (chordStart,t),β) ∈ W) ∧
        (∀ q ∈ W, ∀ x ∈ ball (0 : Fibre) r,
          compactChordSplice (trineGluingChordReadout u.map D ψ)
            (trineGluingChordReadout v.map D ψ) eL eR (q,x) ∈ ball 0 rChart ∧
          (fiberDerivative (compactChordSplice (trineGluingChordReadout u.map D ψ)
            (trineGluingChordReadout v.map D ψ) eL eR) (q,x)).IsInvertible) ∧
        ∀ᶠ ℓ : ℝ in atTop, Nonempty (TrineGluingNonlinearTubeData L R ψ B eL eR N A r W rChart ℓ) := by
  obtain ⟨eL,eR,hMiddle,N,⟨A⟩⟩ := exists_trineHeight_nonlinearSpliceData L R ψ
    ε hε hπ hH hRound hCertT hCertS hx hzero hFrame
  obtain ⟨rChart,hrChart,hChart,hRoundChart⟩ :=
    exists_trineHeight_gluing_round_ball D ε hH hε hπ hRound middle ψ hx hzero
  obtain ⟨r,W,hr,hCap,hW,heL,heR,hΦ,hEnd,hValid,hTubes⟩ :=
    exists_trineHeight_actual_spliceTube_of_alignment ε hε hπ D hH u v T S
      L.tube R.tube L.tube_literal R.tube_literal hδ ψ B hx hFrame eL eR hMiddle
      hLower hUpper L.map_zero R.map_zero hrChart (ball_subset_closedBall.trans hChart)
      A.radius A.radius_pos
  refine ⟨eL,eR,hMiddle,N,A,r,W,rChart,hr,hCap,hW,hrChart,hChart,hRoundChart,hΦ,hEnd,hValid,?_⟩
  filter_upwards [hTubes,A.background,eventually_ge_atTop (4 : ℝ)] with ℓ hTube hBackground hLong
  obtain ⟨C,hRadius,hCompact,hLiteral,hMap,hNeck,hJac,hPlanes,hTraces⟩ := hTube
  have hq (z : Point) : spatialSpliceMiddleFeature
      (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S) ℓ z =
      (trineSpatialFeatures u.map T (stripParameter (z.1+ℓ),chordParameter z.2),
        trineSpatialFeatures v.map S (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1) := by
    simp only [spatialSpliceMiddleFeature,trineSpatialResidualFeatureMap,Prod.fst_add,Prod.fst_sub,
      Prod.snd_add,Prod.snd_sub,add_zero,sub_zero]
  have hMiddleRead (z : Point) (hz : z ∈ Floer.closedStrip) (hs : |z.1| ≤ ℓ/2)
      (x : Fibre) (hx : x ∈ ball (0 : Fibre) r) := hNeck z hz hs x hx
  simp only [← hq] at hMiddleRead
  have hFrameRead := hJac.2
  simp only [← hq] at hFrameRead
  have hCapC : C.radius ≤ A.radius := hRadius ▸ hCap
  have hSmall : C.radius ≤ 2*A.radius := hCapC.trans (by linarith only [A.radius_pos])
  have hG := A.principal_smooth.mono (prod_mono Subset.rfl (ball_subset_ball hSmall))
  have hF := A.residual_smooth.mono (prod_mono Subset.rfl (ball_subset_ball hSmall))
  have heLC : MapsTo eL (ball 0 C.radius) (ball 0 L.tube.radius) := by rwa [hRadius]
  have heRC : MapsTo eR (ball 0 C.radius) (ball 0 R.tube.radius) := by rwa [hRadius]
  have hΦC : ContDiffOn ℝ ∞ (compactChordSplice
      (trineGluingChordReadout u.map D ψ) (trineGluingChordReadout v.map D ψ) eL eR)
      (W ×ˢ ball 0 C.radius) := by rwa [hRadius]
  have hExact := trineSpatialGluingWholeCoefficients_eq_physical u v T S L R ψ eL eR ℓ C
    heLC heRC hLiteral W hW hΦC (fun z hz hs ↦ by
      have hzs : |z.1| ≤ ℓ/2 := hs.le.trans (by linarith only [hLong])
      have h0 := hMiddleRead z (Ioo_subset_Icc_self hz) hzs 0 (mem_ball_self hr)
      refine ⟨h0.1,fun x hx ↦ ?_⟩
      have hh := hMiddleRead z (Ioo_subset_Icc_self hz) hzs x (hRadius ▸ hx)
      refine ⟨?_,?_,?_⟩
      · rw [hh.2.1]
        exact hChart (ball_subset_closedBall hh.2.2.1)
      · rw [hh.2.1]
        exact hh.2.2.2.1
      · rw [hh.2.1]
        exact hRoundChart z.2 (Ioo_subset_Icc_self hz) _ (ball_subset_closedBall hh.2.2.1))
  exact ⟨{
    tube := C
    radius_eq := hRadius
    radius_cap := hCapC
    compact_literal := hCompact
    literal := hLiteral
    map_zero := hMap
    middle := hMiddleRead
    frame_smooth := hJac.1
    frame_literal := hFrameRead
    middle_planes := hPlanes
    traces := hTraces
    principal_smooth := hG
    residual_smooth := hF
    background_compact := hBackground.1
    background_mem := hBackground.2.1
    background_smooth := hBackground.2.2
    coefficients_exact := hExact }⟩

end JainFirst.Pairwise.TrineAmbient
