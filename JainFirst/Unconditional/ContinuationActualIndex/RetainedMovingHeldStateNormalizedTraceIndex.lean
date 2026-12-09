module

public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingHeldStateSignedIndex
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedTraceProjectors

/-! Pair the already computed fixed-weight index of the actual held moving
state with its two normalized trace projections. The same original raw
projections and signed gaps determine the trace comparison; no new
section, native chord, weight, frame or spectral model is selected. -/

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
local notation "edge" b => ite (b = true) (1 : ℝ) 0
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

/-- Use the selected fixed-parameter state operator and the very same raw
signed projections supplied to its index theorem. Return both idempotence
certificates on the one normalized pair of projections used downstream. -/
theorem retainedMovingHeldStateNormalizedTraceIndex_of_signedEndTests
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
    let Q' := continuationIndexNormalizedEndPlanes Q gain
    let L' := stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 P' 4
    L.IsFredholm ∧ L'.IsFredholm ∧ L.index = L'.index ∧
    (∀ b s, (hω.symplecticFormAt p).IsLagrangian (P' b s)) ∧
    (∀ d b, (hω.symplecticFormAt p).IsLagrangian (Q' d b)) ∧
    (∀ d, Disjoint (Q' d false) (Q' d true)) ∧
    ∃ (Y : Bool → ℝ → Endo) (YE : Bool → Bool → Endo),
      (∀ b s, (Y b s).range = P' b s) ∧ (∀ d b, (YE d b).range = Q' d b) ∧
      (∀ b s w, Y b s (Y b s w) = Y b s w) ∧
      (∀ d b w, YE d b (YE d b w) = YE d b w) ∧
      (∀ b, ContDiff ℝ ∞ (Y b)) ∧
      ∀ d b, ∃ B > (0 : ℝ), ∀ᶠ s in tail d,
        ‖Y b s - YE d b‖ + ‖deriv (Y b) s‖ ≤ B * Real.exp (-r * |s|) := by
  intro v χ p x κ gain vₚ v₀ v₁ vD T₀ T₁ Td hCert hFrame J J₀ hGeom hJ hJs hJ₀ Q hLag hQLag
    Proj ProjEnd hProj hPrange hQrange hProjId hProjEndId hProjRate Jspec hFace hSmoothSpec gap hδ hGap hSpec
    P' Q' L'
  obtain ⟨hFred, hModel, hIndex⟩ :=
    retainedMovingHeldStateIndex_of_signedEndTests hR W forward family hω a₀ hZeroMinus hZeroPlus
      u hStationary F T c hc S C normalize hU hN hiU hleft hrT hTube hr hRaw hMatrix
      T₀ T₁ Td hCert hFrame J J₀ hGeom hJ hJs hJ₀ Q hLag hQLag
      Proj ProjEnd hProj hPrange hQrange hProjId hProjEndId hProjRate
      Jspec hFace hSmoothSpec gap hδ hGap hSpec
  obtain ⟨Y, YE, hY, hYE, hYi, hYEi, hYs, hYr⟩ :=
    exists_continuationIndexSplicedTraceProjectors planes Q Proj ProjEnd
      hProj hPrange hQrange hProjId hProjEndId hProjRate (gain false) (gain true)
  have hGain (d : Bool) : (if d then gain true else gain false) = gain d := by
    cases d <;> rfl
  have hEndRange (d b : Bool) : (YE d b).range = Q' d b := by
    simpa only [Q', continuationIndexNormalizedEndPlanes, hGain] using hYE d b
  have hP' : ∀ b s, (hω.symplecticFormAt p).IsLagrangian (P' b s) :=
    continuationIndexSplicedShear_normalized_traceLagrangian hω p planes hLag (gain false) (gain true)
  have hQ' (d b : Bool) : (hω.symplecticFormAt p).IsLagrangian (Q' d b) := by
    have H := continuationIndexSplicedShear_normalized_traceLagrangian hω p
      (fun j _ ↦ Q d j) (fun j _ ↦ hQLag d j) (gain d) (gain d) b 0
    change (hω.symplecticFormAt p).IsLagrangian ((Q d b).comap
      (continuationIndexSplicedShear (gain d) (gain d) (0,edge b)).toLinearMap) at H
    rw [continuationIndexSplicedShear_constGain] at H
    exact H
  have hDisjoint (d : Bool) : Disjoint (Q' d false) (Q' d true) := by
    apply normalizedFrozenPlanes_disjoint_of_zeroShift (Jspec d)
    exact hSpec d 0 (by simpa only [abs_zero] using hδ.trans_lt (hGap d))
  exact ⟨hFred,hModel,hIndex,hP',hQ',hDisjoint,Y,YE,hY,hEndRange,hYi,hYEi,hYs,hYr⟩

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedMovingHeldStateNormalizedTraceIndex_of_signedEndTests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedMovingHeldStateNormalizedTraceIndex_of_signedEndTests

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
