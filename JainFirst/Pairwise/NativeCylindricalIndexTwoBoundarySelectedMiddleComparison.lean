module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryFixedInverse
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJetsSelected
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The quantitative middle comparison on the chosen original matching
pair comes from its own original C¹ selected profiles. No independently
supplied time-dependent operator bound or decay premise is needed. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 GrowingJets
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

local notation "Point" => (ℝ × ℝ)
local notation "mid" => stripTransportMidpoint
variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
set_option quotPrecheck false in
local notation "nativeForm" D:max => (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

local instance indexTwoBoundarySelectedCentreExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

local notation "Fibre" => ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
  (D → EuclideanSpace ℝ (Fin 2)))

local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Features" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "PairFeature" => (Features × Features × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "inc" => (cobordismFixedBoundary_fullAmbientInclusion D)
local notation "fam" => (family D j₀ j₁ hRange₀ hRange₁ selection)
set_option quotPrecheck false in
local notation "featureOf" u:max => (cobordismFixedBoundaryFeature inc (Strip.map u) ((fam) (u)).frame.matrix)
set_option quotPrecheck false in
local notation "physicalOf" u:max => (cobordismFixedBoundary_physicalFeatures inc (Strip.map u) ((fam) (u)).frame.matrix)

/-- The selected original shift profiles imply the full timed middle
comparison after a fixed trim. Both exact raw operator slots and
the true moving inverse frame jet tend to their correct stationary
values; the limiting principal is the same time-dependent J. -/
theorem exists_selected_actual_timedCentre_close
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    {F₀ F₁ : Features × Fibre → Fibre} {U₀ U₁ : Set (Features × Fibre)}
    {eL eR : Fibre ≃L[ℝ] Fibre} {r₀ r₁ rChart : ℝ}
    (N : CompactNeckBall (featureOf u) (featureOf v) F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ,Fibre) (Xₘ D) Fibre ∞)
    (hx : middle.val chordStart ∈ ψ.source) (hZeroψ : ψ (middle.val chordStart) = 0)
    (hChart : ball (0 : Fibre) rChart ⊆ ψ.target)
    {ε : ℝ} (hε : 0 < ε) :
    let Λ := compactChordSplice F₀ F₁ eL eR
    let J := cobordismFixedBoundary_endComplex A ψ
    ∃ T ≥ (0 : ℝ), ∀ ℓ z, z ∈ openStrip → |z.1| ≤ ℓ-T →
      (actualTimedJet (physicalOf u) (physicalOf v) ℓ z).2.1 ∈ N.features ∧
      dist (TimedCoefficients.timedCentreModel Λ J (actualTimedJet (physicalOf u) (physicalOf v) ℓ z))
        (J (z.2,0),0,1,0) < ε := by
  intro Λ J
  let L := fam u
  let R := fam v
  have hU (t : ChordInterval) : u.map (chordFinish,t) = middle.val chordStart :=
    (u.atInput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t)
  have hV (t : ChordInterval) : v.map (chordStart,t) = middle.val chordStart :=
    (v.atOutput t).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t)
  have hFrameL : CobordismFixedBoundaryMatrixProfile L.frame.matrix true (fun s ↦ Real.exp (-r * |s|)) := by
    simpa only [L.profile_rate] using L.profile.matrix true
  have hFrameR : CobordismFixedBoundaryMatrixProfile R.frame.matrix false (fun s ↦ Real.exp (-r * |s|)) := by
    simpa only [R.profile_rate] using R.profile.matrix false
  have hReadL : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map)
      (u.map (chordFinish,mid)) (!true) r := by
    simpa only [L.profile_rate, ite_true, show (if true = true then chordFinish else chordStart) = chordFinish from rfl] using L.profile.readout true
  have hReadR : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap v.map)
      (v.map (chordStart,mid)) (!false) r := by
    simpa only [R.profile_rate, show (if false = true then chordFinish else chordStart) = chordStart from rfl] using R.profile.readout false
  have hzT : (0 : Fibre) ∈ ψ.target := by rw [← hZeroψ]; exact ψ.map_source hx
  apply TimedCoefficients.timedCentreModel_close_after_fixedTrim (X := Features) (Y := Features) (E := Fibre)
    (featureOf u) (featureOf v) N (cobordismFixedBoundary_endComplex A ψ) ψ.open_target hzT hChart
    (contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ)
    (physicalOf u) (physicalOf v)
    (contDiffOn_cobordismFixedBoundary_physicalFeatures inc u.map L.frame u.smooth)
    (contDiffOn_cobordismFixedBoundary_physicalFeatures inc v.map R.frame v.smooth)
    (originalLimitFeature inc u.map L.frame true) (originalLimitFeature inc v.map R.frame false)
    (contDiff_originalLimitFeature inc u.map L.frame true) (contDiff_originalLimitFeature inc v.map R.frame false) _ _ _ _ hε
  · intro t ht
    exact originalLimitFeature_eq_face inc u.map L.frame true (fun t ↦ (hU t).trans (hU mid).symm) hFrameL t ht
  · intro t ht
    exact originalLimitFeature_eq_face inc v.map R.frame false (fun t ↦ (hV t).trans (hV mid).symm) hFrameR t ht
  · exact originalFeatureJet_tendsto_limit inc u.map L.frame u.smooth true
      (show 0 < r from L.profile_rate ▸ L.profile.rate_pos) hReadL hFrameL
  · exact originalFeatureJet_tendsto_limit inc v.map R.frame v.smooth false
      (show 0 < r from R.profile_rate ▸ R.profile.rate_pos) hReadR hFrameR

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_actual_timedCentre_close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_actual_timedCentre_close
