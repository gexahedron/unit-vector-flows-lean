module

public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingHeldStateCoefficientRate
public import JainFirst.Unconditional.ContinuationActualIndex.ActualMovingFrozenNativeGaugeCancellation
public import JainFirst.Unconditional.ContinuationActualIndex.ActualCompactPrincipalCoefficient
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedActualSplicedState
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmLiteralOperator

/-! Attach the actual stored moving state to the retained-weight index
comparison, keeping the signed normalized spectral input explicit. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 Analysis NativeInterface.V2 GraphTrace
  Native.StripAnalysis Native.Slice.Block
  JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {D Z : Type} [Fintype D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Feature" => (Point × (ℝ × CobordismFixedBoundaryFeatures Fibre Ambient))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "Jet" => Fibre × Fibre × Fibre
local notation "mid" => stripTransportMidpoint
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D
set_option quotPrecheck false in
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- Call the already proved signed splice comparison on the literal operator
of the stored moving state. Coefficient decay and gauge cancellation both
use its one actual frozen pair, not independently chosen end models. -/
theorem retainedMovingHeldStateIndex_of_signedEndTests
    {R : ℝ} (hR : 0 < R) (W : NativeCylindricalTestWindow hR) (forward : Bool)
    {D₀ : ContinuationData ωE} {Pminus Pplus : StripData ωE} {O K : Set Target}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K)
    (hω : (ωE).IsNondegenerate) (a₀ : HilbertParameters)
    (hZeroMinus : ∀ t x, Pminus.hamiltonian (t,x) = 0)
    (hZeroPlus : ∀ t x, Pplus.hamiltonian (t,x) = 0)
    {lo hi : ChordInterval → Set Target} {input output : C(ChordInterval,Target)}
    (u : ContinuationStrip (family.data a₀) lo hi input output)
    (hStationary : ∀ d t, u.map (face d,t) = u.map (face d,chordStart))
    {j₀ : SmoothEmbedding I₀ Model ∞ N₀ Target} {j₁ : SmoothEmbedding I₁ Model ∞ N₁ Target}
    (F : CobordismFixedBoundaryAmbientFrame incl (planarGaugePullbackCenter W forward u.map))
    (T : CobordismFixedBoundaryCompactTube incl j₀ j₁ (planarGaugePullbackCenter W forward u.map) F.matrix)
    (c : C(ChordInterval,ℝ)) (hc : ∀ s, c (stripParameter s) = continuationBoundedLength 1 s)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Fibre}
    (S : SpatialStripTube Model (M := Target) δ planes)
    {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := Fibre) 4}
    {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4}
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (normalize : Ambient → Target) {U : Set Ambient} (hU : IsOpen U)
    (hN : ContMDiffOn 𝓘(ℝ,Ambient) Model ∞ normalize U)
    (hiU : MapsTo incl univ U) (hleft : LeftInverse normalize incl)
    (hrT : S.radius ≤ T.radius)
    (hTube : ∀ a w, S.compactTube (a,w) =
      planarGaugeMotion W (taperedGaugeClock forward a) (T.tube (a,w)))
    {r : ℝ} (hr : 0 < r)
    (hRaw : ∀ d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖incl (stripMap u.map (s,t))-incl (u.map (face d,chordStart))‖ +
      ‖fderivWithin ℝ (incl ∘ stripMap u.map) closedStrip (s,t)‖ ≤ B * Real.exp (-r * |s|))
    (hMatrix : ∀ d, CobordismFixedBoundaryMatrixProfile F.matrix d (fun s ↦ Real.exp (-r * |s|))) :
    let v := planarGaugePullbackCenter W forward u.map
    let χ : C(Square,Feature) :=
      compactContinuationPhysicalFeature forward c (cobordismFixedBoundaryFeature incl v F.matrix)
    let p := v (mid,mid)
    let x (d : Bool) := u.map (face d,chordStart)
    let κ (d : Bool) := movingBoundaryClock forward (face d)
    let gain (d : Bool) :=
      κ d * selectedPlanarProfileDerivative W (planarGaugeMotion W (-κ d) (x d)).1.1
    let vₚ : C(Square,ℂ) := ⟨fun a ↦ (v a).1.1,v.continuous.fst.fst⟩
    let v₀ : C(Square,UnitSphere) := ⟨fun a ↦ (v a).1.2.1,v.continuous.fst.snd.fst⟩
    let v₁ : C(Square,UnitSphere) := ⟨fun a ↦ (v a).1.2.2,v.continuous.fst.snd.snd⟩
    let vD : C(Square,D → UnitSphere) := ⟨fun a ↦ (v a).2,v.continuous.snd⟩
    ∀ (T₀ : SphereStripTransport v₀) (T₁ : SphereStripTransport v₁) (Td : StripProductTransport vD),
    (∀ j, SphereStripCertifiedTails (stripSphereCoordinate vD j) (Td.coords j).matrix) →
    (∀ a, F.matrix a = (mixedStageCobordismRelativeProductRotationFrame D vₚ v₀ v₁ vD T₀ T₁ Td).matrix a) →
    ∀ (J : C(Square,AlmostComplexStructure Fibre)) (J₀ : AlmostComplexStructure Fibre),
    (∀ a, J a = (D₀.targetStructure (χ a).1 (u.map a)).transport
      (retainedMovingPhysicalVerticalFrame W forward u.map F a).symm.toLinearEquiv) →
    (∀ a, (hω.symplecticFormAt p).Compatible (J a)) →
    ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) closedStrip →
    (hω.symplecticFormAt p).Compatible J₀ →
    ∀ (Q : Bool → Bool → Submodule ℝ Fibre),
    (∀ b s, (hω.symplecticFormAt p).IsLagrangian (planes b s)) →
    (∀ d b, (hω.symplecticFormAt p).IsLagrangian (Q d b)) →
    ∀ (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Bool → Endo),
    (∀ b, ContDiff ℝ ∞ (Proj b)) →
    (∀ b s, (Proj b s).range = planes b s) →
    (∀ d b, (ProjEnd d b).range = Q d b) →
    (∀ b s w, Proj b s (Proj b s w) = Proj b s w) →
    (∀ d b w, ProjEnd d b (ProjEnd d b w) = ProjEnd d b w) →
    (∀ d b, ∃ B > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - ProjEnd d b‖ + ‖deriv (Proj b) s‖ ≤ B * Real.exp (-r * |s|)) →
    ∀ (Jspec : Bool → ℝ → AlmostComplexStructure Fibre),
    (∀ d t, t ∈ Width → (J (face d,chordParameter t)).transport
      (continuationIndexFibreShearEquiv ((chordParameter t : ℝ) * gain d)).symm.toLinearEquiv =
        Jspec d t) →
    (∀ d, ContDiffOn ℝ ∞ (fun t ↦ (Jspec d t).toLinearMap.toContinuousLinearMap) Width) →
    ∀ (gap : Bool → ℝ), 0 ≤ δ → (∀ d, δ < gap d) →
    (let _ : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
      ∀ d a, |a| < gap d → StripGluing.TransverseChordPlanes (shiftGenerator (Jspec d) a)
        (continuationIndexNormalizedEndPlanes Q gain d false)
        (continuationIndexNormalizedEndPlanes Q gain d true)) →
    let P' := continuationIndexNormalizedPlanes planes (gain false) (gain true)
    let L' := stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 P' 4
    L.IsFredholm ∧ L'.IsFredholm ∧ L.index = L'.index := by
  intro v χ p x κ gain vₚ v₀ v₁ vD T₀ T₁ Td hCert hFrame J J₀ hGeom hJ hJs hJ₀ Q hLag hQLag
    Proj ProjEnd hProj hPrange hQrange hProjId hProjEndId hProjRate Jspec hFace hSmoothSpec gap hδ hGap hSpec
  let q : Feature × Fibre → Ambient := continuationPhysicalReadout W T.smoothReadout
  let P : Bool → ℝ → Endo × Endo :=
    fun d ↦ retainedMovingHeldFrozenNativePair W forward d family a₀ u.map F T normalize
  let JEnd (d : Bool) (t : ℝ) : Endo := (P d t).1
  let SEnd (d : Bool) (t : ℝ) : Endo := (P d t).2
  let Jp := stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)
  have hu : ContDiffOn ℝ ∞ (incl ∘ stripMap u.map) closedStrip :=
    ((incl).contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have hRead (z : Point) (_hz : z ∈ closedStrip) (w : Fibre) (hw : w ∈ ball 0 S.radius) :
      q (stripMap χ z,w) = incl (S.tube (z,w)) :=
    continuationPhysicalReadout_eq_tube W forward F T c S hrT hTube z hw
  have hJp : EqOn C.statePrincipal Jp closedStrip :=
    retainedMovingSection_principal_eq_exactHeldPhysicalPrincipal W forward family a₀ u F T c hc S C
      J hGeom hJs.continuousOn hRead
  have hCoeffRate (d : Bool) : ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖Jp (s,t) - JEnd d t‖ + ‖C.statePotential (s,t) - SEnd d t‖ ≤ B * Real.exp (-r * |s|) := by
    obtain ⟨B,hB,hBounds⟩ := hRaw d
    obtain ⟨M,hM,hRate⟩ := retainedMovingHeldStateCoefficient_expRate hR W forward d family hω a₀
      u.map (x d) (hStationary d) hu F T c hc S C normalize hU hN hiU hleft
      hr hB hBounds (hMatrix d) hrT hTube
    refine ⟨M,hM,hRate.mono ?_⟩
    intro s hs t ht
    have hz : (s,t) ∈ closedStrip := ht
    rw [← hJp hz]
    exact hs t ht
  have hCancel (d : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) (w : Fibre) :
      JEnd d t (deriv (fun τ ↦ continuationIndexFibreShear (D := D) (τ * gain d)) t w) +
        SEnd d t (continuationIndexFibreShear (t * gain d) w) = 0 := by
    obtain ⟨B,hB,hBounds⟩ := hRaw d
    have hρ := cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d
    obtain ⟨_,hb,_⟩ := retainedMovingPhysicalFeature_tailFirstJet hR W forward d c hc
      u.map (x d) (hStationary d) hu F hρ hB hBounds (hMatrix d)
    have h :=
      retainedMovingFrozenNativeGauge_cancels hR W forward d hω family a₀ hZeroMinus hZeroPlus
        u.map (x d) (hStationary d) F T c hc normalize hU hN hiU (hMatrix d).1
        T₀ T₁ Td hCert hFrame hb t ht w
    simpa only [JEnd,SEnd,P,retainedMovingHeldFrozenNativePair,gain,κ,x,fderiv_apply_one_eq_deriv] using h
  obtain ⟨M,hNative,hL⟩ := C.exists_exactStateOperator
  have hM : ∀ᵐ z ∂μ, ∀ w : Jet,
      M z w = w.2.1 + Jp z w.2.2 + C.statePotential z w.1 := by
    have hOpenSet : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
    filter_upwards [hNative,ae_restrict_mem hOpenSet.measurableSet] with z hz hOpen w
    rw [← hJp (Ioo_subset_Icc_self hOpen)]
    exact hz w
  obtain ⟨hFred,hModel,hIndex,_⟩ := selectedSplicedStateIndex_eq_constantWithTraceReadback
    hω p J hJ hJs J₀ hJ₀ planes Q hLag hQLag Proj ProjEnd hProj hPrange hQrange hProjId hProjEndId
    hr hProjRate gain C.statePotential C.statePotential_smooth.continuousOn JEnd SEnd hCancel hCoeffRate
    Jspec hFace hSmoothSpec gap hδ hGap hSpec M hM
  rw [hL] at hFred hIndex
  exact ⟨hFred,hModel,hIndex⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingHeldStateIndex_of_signedEndTests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingHeldStateIndex_of_signedEndTests

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
