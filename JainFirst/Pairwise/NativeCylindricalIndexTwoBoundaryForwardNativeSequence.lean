module
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSequence
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardClass
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground
public import JainFirst.Floer.CompactControlledEmbeddedRetracts
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardReadout

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The selected original completed packets produce true index-two
forward sequences, at the same retained δ and actual fitted equations.
This is the forward implication of the boundary characterization only. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 CoefficientAssembly
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined JainFirst.Unconditional.Gluing JainFirst.Pairwise.GraphTrace
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

local instance forwardNativeSequenceGenericFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem forwardNativeSequence_value_norm_le
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
    (U : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4)
    (V : ℝ) (hV : ‖U.fullBoundedValue‖ ≤ V) :
    ‖U.fullBoundedValue x‖ ≤ V * ‖x‖ :=
  (U.fullBoundedValue.le_opNorm x).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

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
local notation "inc" => (cobordismFixedBoundary_fullAmbientInclusion D)
local notation "fam" => (family D j₀ j₁ hRange₀ hRange₁ selection)
set_option quotPrecheck false in
local notation "pOf" u:max => (cobordismFixedBoundaryTracePlanes j₀ j₁ (u).map (fam u).frame.frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u))
set_option quotPrecheck false in
local notation "feat" u:max => (cobordismFixedBoundaryFeature inc (u).map (fam u).frame.matrix)
set_option quotPrecheck false in
local notation "Pcert" u:max => (MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u (fam u).frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u) (fam u).reference)

local notation "Point" => (ℝ × ℝ)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local notation "Target" => (StripLp (E := Fibre) 4)
local notation "Symbol" => (Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ ν)
local notation "Features" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "PairFeature" => (Features × Features × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))

local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "Square" => (ChordInterval × ChordInterval)

/-- Read the original two selected corrected sections and their own
exact finite Darboux data into the checked-in broken-convergence
predicate. No independent cap, chart or replacement profiles enter
the result. The actual signed class is identified before proving
energy equality and full index two. -/
theorem selected_native_cylindrical_forward_sequence
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (hLag₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (c : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = c.val chordStart → j₁ p₁ = c.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle) (w : ℕ → Strip A input output)
    (hu : levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 1)
    (hv : levelIndex D j₀ j₁ hRange₀ hRange₁ selection v = 1)
    (hDistinct : input ≠ output)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (C₀ : CobordismFixedBoundarySpatialSectionData A (fam u).tube δ (pOf u))
    (C₁ : CobordismFixedBoundarySpatialSectionData A (fam v).tube δ (pOf v))
    (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ,Fibre) (Xₘ D) Fibre ∞)
    (hx : middle.val chordStart ∈ ψ.source) (hZeroψ : ψ (middle.val chordStart) = 0)
    (eL eR : Fibre ≃L[ℝ] Fibre) (B : Bool → Submodule ℝ Fibre)
    {F₀ F₁ : Features × Fibre → Fibre} {U₀ U₁ : Set (Features × Fibre)}
    {rChart : ℝ} (N : CompactNeckBall (feat u) (feat v) F₀ F₁ U₀ U₁ eL eR
      (fam u).tube.radius (fam v).tube.radius rChart)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hRead₀ : ∀ q x, x ∈ ball (0 : Fibre) (fam u).tube.radius → F₀ ((feat u) q,x) = ψ ((fam u).tube.tube (q,x)))
    (hRead₁ : ∀ q x, x ∈ ball (0 : Fibre) (fam v).tube.radius → F₁ ((feat v) q,x) = ψ ((fam v).tube.tube (q,x)))
    (hSource₀ : ∀ q x, x ∈ ball (0 : Fibre) (fam u).tube.radius → ((feat u) q,x) ∈ U₀ → (fam u).tube.tube (q,x) ∈ ψ.source)
    (hSource₁ : ∀ q x, x ∈ ball (0 : Fibre) (fam v).tube.radius → ((feat v) q,x) ∈ U₁ → (fam v).tube.tube (q,x) ∈ ψ.source)
    (hChart : ball (0 : Fibre) rChart ⊆ ψ.target)
    (ℓ : ℕ → ℝ) (hℓ₀ : ∀ n, 2 ≤ ℓ n) (hℓ : Tendsto ℓ atTop atTop)
    {ρ Mnorm : ℝ} (m : ℝ → Point →ᵇ TimedJet) (off : ℝ → Target) (coeff : ℝ → Symbol)
    (hOff : Tendsto off atTop (𝓝 0))
    (U : ∀ n, SpatialStripTube (Iₘ D) (M := Xₘ D) δ (DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B (ℓ n)))
    (E₀ : ∀ n, StripW1p δ (DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B (ℓ n)) 4 → Target)
    (L₀' : ∀ n, StripW1p δ (DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B (ℓ n)) 4 →L[ℝ] Target)
    (x : ∀ n, StripW1p δ (DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B (ℓ n)) 4)
    (hPack : ∀ᶠ n in atTop,
      RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ (ℓ n) ρ (U n) (m (ℓ n)) (off (ℓ n))
        (E₀ n) (L₀' n) (coeff (ℓ n)) ∧
      (w n).map = (U n).map (x n) ∧ x n ∈ (U n).region ∧ ‖x n‖ ≤ 2*Mnorm*‖off (ℓ n)‖) :
    StripBrokenConverges A w u v ∧
      ∀ᶠ n in atTop, (w n).polygonClass = u.polygonClass + v.polygonClass ∧
        (w n).energy = u.energy+v.energy ∧
        levelIndex D j₀ j₁ hRange₀ hRange₁ selection (w n) = 2 ∧ (w n).Nonstationary := by
  let p₀ := lower_mem_range D j₀ hRange₀ u
  let p₁ := upper_mem_range D j₁ hRange₁ u
  let q₀ := lower_mem_range D j₀ hRange₀ v
  let q₁ := upper_mem_range D j₁ hRange₁ v
  have hRead := eventually_retained_forward_band_readout p₀ p₁ q₀ q₁ C₀ C₁ ψ eL eR N u.smooth v.smooth
    hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart
  have hS (q : Square) : C₀.S.compactTube (q,0) = u.map q := by
    exact (C₀.S.map_zero q).symm.trans (congrArg (fun f : C(Square,Xₘ D) ↦ f q) C₀.centre)
  have hT (q : Square) : C₁.S.compactTube (q,0) = v.map q := by
    exact (C₁.S.map_zero q).symm.trans (congrArg (fun f : C(Square,Xₘ D) ↦ f q) C₁.centre)
  have hψ : (0 : Fibre) ∈ ψ.target := hZeroψ ▸ ψ.map_source hx
  have hStationary (t : ChordInterval) : middle.val t = ψ.symm 0 := by
    rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t,← hZeroψ]
    exact (ψ.toPartialEquiv.left_inv hx).symm
  let : Nonempty N₀ := ⟨Classical.choose (p₀ chordStart)⟩
  let : Nonempty N₁ := ⟨Classical.choose (p₁ chordStart)⟩
  obtain ⟨Rtr⟩ := nonempty_squareNeighborhoodRetracts_of_ambientEmbedding inc j₀ j₁
  have Rliteral : SquareNeighborhoodRetracts (Xₘ D) Ambient L₀ L₁ := hRange₀ ▸ hRange₁ ▸ Rtr
  obtain ⟨V,hV,hVal⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm (I := Iₘ D)
    (M := Xₘ D) δ hδ
  have hLim : Tendsto (fun n ↦ (V*(2*Mnorm))*‖off (ℓ n)‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero,mul_zero,Function.comp_apply] using (hOff.comp hℓ).norm.const_mul (V*(2*Mnorm))
  have hs : Tendsto (fun n ↦ ‖(U n).fullBoundedValue (x n)‖) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) _ hLim
    filter_upwards [hPack] with n hn
    calc
      _ ≤ V*‖x n‖ := forwardNativeSequence_value_norm_le (U n) (x n) V (hVal _ (U n))
      _ ≤ V*(2*Mnorm*‖off (ℓ n)‖) := mul_le_mul_of_nonneg_left hn.2.2.2 hV.le
      _ = (V*(2*Mnorm))*‖off (ℓ n)‖ := by ring
  have hMaps : ∀ᶠ n in atTop, x n ∈ (U n).region ∧
      (U n).tube = DirectSplice.tube ψ C₀.S C₁.S eL eR (ℓ n) ∧ (w n).map = (U n).map (x n) :=
    hPack.mono fun _ h ↦ ⟨h.2.2.1,h.1.2.1,h.2.1⟩
  obtain ⟨hBody,hClass⟩ := cylindrical_forward_sequence_geometry_and_class Rliteral hClosed₀ hClosed₁
    u v w C₀.S C₁.S hS hT ψ hψ hStationary (feat u) (feat v) N
    ℓ hℓ₀ hℓ _ U x hMaps ((hℓ.eventually hRead).mono fun n hn z hz hb y hy => by
      simpa only [spatialSpliceMiddleFeature,cobordismFixedBoundary_physicalFeatures,
        Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero] using hn z hz hb y hy) hs
  obtain ⟨hBroken,_⟩ := forwardCylindrical_brokenConverges_of_class D j₀ j₁ hRange₀ hRange₁ selection
    hEI hZero hLag₀ hLag₁ hTrans u v w hu hv ℓ hℓ hBody hClass
  refine ⟨hBroken,hClass.mono fun n hn ↦ ?_⟩
  obtain ⟨hEnergy,hIndex⟩ := forwardCylindrical_energy_and_index_of_actual_class
    D j₀ j₁ hRange₀ hRange₁ selection hEI hZero hLag₀ hLag₁ hTrans u v (w n) hu hv hn
  exact ⟨hn,hEnergy,hIndex,nonstationary_of_distinct_chords (w n) hDistinct⟩

/-- The properties of the cofinal real-length corrections hold for
every sufficiently long real length and **any actual packet** with the
same original retained data. Otherwise one chooses an unbounded bad
sequence and applies the exact same physical comparison already
proved above. This does not claim that the real-family choice is
continuous or that differing lengths have differing quotient points. -/
theorem selected_native_cylindrical_forward_all_long
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (hLag₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (c : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = c.val chordStart → j₁ p₁ = c.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    (hu : levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = 1)
    (hv : levelIndex D j₀ j₁ hRange₀ hRange₁ selection v = 1)
    (hDistinct : input ≠ output)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (C₀ : CobordismFixedBoundarySpatialSectionData A (fam u).tube δ (pOf u))
    (C₁ : CobordismFixedBoundarySpatialSectionData A (fam v).tube δ (pOf v))
    (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ,Fibre) (Xₘ D) Fibre ∞)
    (hx : middle.val chordStart ∈ ψ.source) (hZeroψ : ψ (middle.val chordStart) = 0)
    (eL eR : Fibre ≃L[ℝ] Fibre) (B : Bool → Submodule ℝ Fibre)
    {F₀ F₁ : Features × Fibre → Fibre} {U₀ U₁ : Set (Features × Fibre)}
    {rChart : ℝ} (N : CompactNeckBall (feat u) (feat v) F₀ F₁ U₀ U₁ eL eR
      (fam u).tube.radius (fam v).tube.radius rChart)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hRead₀ : ∀ q x, x ∈ ball (0 : Fibre) (fam u).tube.radius → F₀ ((feat u) q,x) = ψ ((fam u).tube.tube (q,x)))
    (hRead₁ : ∀ q x, x ∈ ball (0 : Fibre) (fam v).tube.radius → F₁ ((feat v) q,x) = ψ ((fam v).tube.tube (q,x)))
    (hSource₀ : ∀ q x, x ∈ ball (0 : Fibre) (fam u).tube.radius → ((feat u) q,x) ∈ U₀ → (fam u).tube.tube (q,x) ∈ ψ.source)
    (hSource₁ : ∀ q x, x ∈ ball (0 : Fibre) (fam v).tube.radius → ((feat v) q,x) ∈ U₁ → (fam v).tube.tube (q,x) ∈ ψ.source)
    (hChart : ball (0 : Fibre) rChart ⊆ ψ.target)
    {ρ Mnorm : ℝ} (m : ℝ → Point →ᵇ TimedJet) (off : ℝ → Target) (coeff : ℝ → Symbol)
    (hOff : Tendsto off atTop (𝓝 0)) :
    ∀ᶠ ℓ : ℝ in atTop,
      let P := DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B ℓ
      let Dom := StripW1p δ P 4
      ∀ (U : SpatialStripTube (Iₘ D) (M := Xₘ D) δ P)
        (E₀ : Dom → Target) (L₀' : Dom →L[ℝ] Target) (x : Dom) (w : Strip A input output),
        (RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U (m ℓ) (off ℓ) E₀ L₀' (coeff ℓ) ∧
          w.map = U.map x ∧ x ∈ U.region ∧ ‖x‖ ≤ 2*Mnorm*‖off ℓ‖) →
        w.polygonClass = u.polygonClass + v.polygonClass ∧ w.energy = u.energy+v.energy ∧
          levelIndex D j₀ j₁ hRange₀ hRange₁ selection w = 2 ∧ w.Nonstationary := by
  classical
  by_contra hBad
  obtain ⟨ℓ,hℓ₀,hEach⟩ : ∃ ℓ : ℕ → ℝ, (∀ (n : ℕ), max 2 (n : ℝ) ≤ ℓ n) ∧
      ∀ (n : ℕ), ¬ (let P := DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B (ℓ n)
        let Dom := StripW1p δ P 4
        ∀ (U : SpatialStripTube (Iₘ D) (M := Xₘ D) δ P)
          (E₀ : Dom → Target) (L₀' : Dom →L[ℝ] Target) (x : Dom) (w : Strip A input output),
          (RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ (ℓ n) ρ U
            (m (ℓ n)) (off (ℓ n)) E₀ L₀' (coeff (ℓ n)) ∧
            w.map = U.map x ∧ x ∈ U.region ∧ ‖x‖ ≤ 2*Mnorm*‖off (ℓ n)‖) →
          w.polygonClass = u.polygonClass + v.polygonClass ∧ w.energy = u.energy+v.energy ∧
            levelIndex D j₀ j₁ hRange₀ hRange₁ selection w = 2 ∧ w.Nonstationary) := by
    choose ℓ hℓ hEach using fun (n : ℕ) ↦ frequently_atTop.1 (not_eventually.1 hBad) (max 2 (n : ℝ))
    exact ⟨ℓ,hℓ,hEach⟩
  let P (n : ℕ) := DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B (ℓ n)
  have hPick (n : ℕ) :
      ∃ (U : SpatialStripTube (Iₘ D) (M := Xₘ D) δ (P n))
        (E₀ : StripW1p δ (P n) 4 → Target) (L₀' : StripW1p δ (P n) 4 →L[ℝ] Target)
        (x : StripW1p δ (P n) 4) (w : Strip A input output),
        (RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ (ℓ n) ρ U
          (m (ℓ n)) (off (ℓ n)) E₀ L₀' (coeff (ℓ n)) ∧
          w.map = U.map x ∧ x ∈ U.region ∧ ‖x‖ ≤ 2*Mnorm*‖off (ℓ n)‖) ∧
        ¬ (w.polygonClass = u.polygonClass + v.polygonClass ∧ w.energy = u.energy+v.energy ∧
          levelIndex D j₀ j₁ hRange₀ hRange₁ selection w = 2 ∧ w.Nonstationary) := by
    have H := hEach n
    dsimp only at H
    by_contra hNo
    apply H
    intro U E₀ L₀' x w hh
    by_contra hFail
    exact hNo ⟨U,E₀,L₀',x,w,hh,hFail⟩
  choose U E₀ L₀' x w hPack hFail using hPick
  have hℓ : Tendsto ℓ atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro c
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop c)] with n hn
    exact hn.trans ((le_max_right (2:ℝ) (n:ℝ)).trans (hℓ₀ n))
  have hAll := selected_native_cylindrical_forward_sequence D j₀ j₁ hRange₀ hRange₁ selection
    hEI hZero hClosed₀ hClosed₁ hLag₀ hLag₁ hTrans u v w hu hv hDistinct hδ C₀ C₁ ψ hx hZeroψ eL eR B N
    hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart
    ℓ (fun n ↦ (le_max_left (2:ℝ) (n:ℝ)).trans (hℓ₀ n)) hℓ m off coeff hOff U E₀ L₀' x
    (Eventually.of_forall hPack)
  obtain ⟨n,hn⟩ := hAll.2.exists
  exact hFail n hn

/-- Actual physical errors on the two full exterior half strips and
on the genuine central band, uniformly over all small selected
corrections at every sufficiently large physical neck length. These are
the exact same three observations used for global phase localisation. -/
theorem selected_native_cylindrical_forward_physical_limits
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (C₀ : CobordismFixedBoundarySpatialSectionData A (fam u).tube δ (pOf u))
    (C₁ : CobordismFixedBoundarySpatialSectionData A (fam v).tube δ (pOf v))
    (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ,Fibre) (Xₘ D) Fibre ∞)
    (hx : middle.val chordStart ∈ ψ.source) (hZeroψ : ψ (middle.val chordStart) = 0)
    (eL eR : Fibre ≃L[ℝ] Fibre) (B : Bool → Submodule ℝ Fibre)
    {F₀ F₁ : Features × Fibre → Fibre} {U₀ U₁ : Set (Features × Fibre)}
    {rChart : ℝ} (N : CompactNeckBall (feat u) (feat v) F₀ F₁ U₀ U₁ eL eR
      (fam u).tube.radius (fam v).tube.radius rChart)
    (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁)
    (hF₀ : ContDiffOn ℝ ∞ F₀ U₀) (hF₁ : ContDiffOn ℝ ∞ F₁ U₁)
    (hRead₀ : ∀ q x, x ∈ ball (0 : Fibre) (fam u).tube.radius → F₀ ((feat u) q,x) = ψ ((fam u).tube.tube (q,x)))
    (hRead₁ : ∀ q x, x ∈ ball (0 : Fibre) (fam v).tube.radius → F₁ ((feat v) q,x) = ψ ((fam v).tube.tube (q,x)))
    (hSource₀ : ∀ q x, x ∈ ball (0 : Fibre) (fam u).tube.radius → ((feat u) q,x) ∈ U₀ → (fam u).tube.tube (q,x) ∈ ψ.source)
    (hSource₁ : ∀ q x, x ∈ ball (0 : Fibre) (fam v).tube.radius → ((feat v) q,x) ∈ U₁ → (fam v).tube.tube (q,x) ∈ ψ.source)
    (hChart : ball (0 : Fibre) rChart ⊆ ψ.target)
    {Mnorm : ℝ} (off : ℝ → Target) (hOff : Tendsto off atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
      let P := DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B ℓ
      ∀ (U : SpatialStripTube (Iₘ D) (M := Xₘ D) δ P) (x : StripW1p δ P 4)
        (w : Strip A input output), w.map = U.map x → x ∈ U.region →
        U.tube = DirectSplice.tube ψ C₀.S C₁.S eL eR ℓ →
        ‖x‖ ≤ 2*Mnorm*‖off ℓ‖ →
        (∀ s ≤ -1, ∀ t : ChordInterval,
          dist (w.map (stripParameter s,t)) (u.map (stripParameter (s+ℓ),t)) < ε) ∧
        (∀ s ≥ 1, ∀ t : ChordInterval,
          dist (w.map (stripParameter s,t)) (v.map (stripParameter (s-ℓ),t)) < ε) ∧
        (∀ s, |s| ≤ 1 → ∀ t : ChordInterval,
          dist (w.map (stripParameter s,t)) (middle.val t) < ε) := by
  intro ε hε
  let p₀ := lower_mem_range D j₀ hRange₀ u
  let p₁ := upper_mem_range D j₁ hRange₁ u
  let q₀ := lower_mem_range D j₀ hRange₀ v
  let q₁ := upper_mem_range D j₁ hRange₁ v
  have hRead := eventually_retained_forward_band_readout p₀ p₁ q₀ q₁ C₀ C₁ ψ eL eR N u.smooth v.smooth
    hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart
  have hS (q : Square) : C₀.S.compactTube (q,0) = u.map q := by
    exact (C₀.S.map_zero q).symm.trans (congrArg (fun f : C(Square,Xₘ D) ↦ f q) C₀.centre)
  have hT (q : Square) : C₁.S.compactTube (q,0) = v.map q := by
    exact (C₁.S.map_zero q).symm.trans (congrArg (fun f : C(Square,Xₘ D) ↦ f q) C₁.centre)
  have hψ : (0 : Fibre) ∈ ψ.target := hZeroψ ▸ ψ.map_source hx
  have hStationary (t : ChordInterval) : middle.val t = ψ.symm 0 := by
    rw [JainFirst.Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t,← hZeroψ]
    exact (ψ.toPartialEquiv.left_inv hx).symm
  obtain ⟨Rmax,hRmax,hHit⟩ := Metric.isOpen_iff.1 ψ.open_target (0 : Fibre) hψ
  have hR : 0 < Rmax/2 := half_pos hRmax
  have hRtarget : closedBall (0 : Fibre) (Rmax/2) ⊆ ψ.target := by
    intro q hq
    exact hHit ((mem_closedBall.1 hq).trans_lt (by linarith))
  obtain ⟨ηE,hηE,hExt⟩ := cylindrical_uniform_correctedExterior C₀.S C₁.S u.map v.map hS hT ψ eL eR hε
  obtain ⟨ηM,hηM,hCent⟩ := cylindrical_correctedMiddle_uniform_packet C₀.S C₁.S ψ (feat u) (feat v) N
    hψ hR hRtarget hε
  obtain ⟨V,hV,hVal⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm (I := Iₘ D)
    (M := Xₘ D) δ hδ
  have hLim : Tendsto (fun ℓ ↦ (V*(2*Mnorm))*‖off ℓ‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero,mul_zero] using hOff.norm.const_mul (V*(2*Mnorm))
  have hSmall := hLim.eventually_lt_const (lt_min hηE hηM)
  filter_upwards [hSmall,hCent,hRead] with ℓ hSmall hCent hRead
  dsimp only
  intro U x w hMap hx hTube hNorm
  have hη : ‖U.fullBoundedValue x‖ < min ηE ηM := by
    calc
      _ ≤ V*‖x‖ := forwardNativeSequence_value_norm_le U x V (hVal _ U)
      _ ≤ V*(2*Mnorm*‖off ℓ‖) := mul_le_mul_of_nonneg_left hNorm hV.le
      _ = (V*(2*Mnorm))*‖off ℓ‖ := by ring
      _ < _ := hSmall
  have hE := hExt ℓ U x hx hTube (hη.trans_le (min_le_left _ _))
  have hC := hCent U x ⟨hx,hTube,fun z hz hs ξ hξ ↦ by
    simpa only [spatialSpliceMiddleFeature,cobordismFixedBoundary_physicalFeatures,
      Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero] using (hRead z hz hs ξ hξ).1,
    fun z hz hs ξ hξ ↦ (hRead z hz hs ξ hξ).2⟩ (hη.trans_le (min_le_right _ _))
  have hAt (m : C(Square,Xₘ D)) (s : ℝ) (t : ChordInterval) :
      stripMap m (s,(t : ℝ)) = m (stripParameter s,t) := by
    change m (stripParameter s,chordParameter (t : ℝ)) = _
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    rw [ht]
  refine ⟨?_,?_,?_⟩
  · intro s hs t
    have h := hE.1 (s,(t : ℝ)) t.property hs
    change dist (stripMap (U.map x) (s,(t : ℝ))) (stripMap u.map (s+ℓ,(t : ℝ)+0)) < ε at h
    simpa only [hMap,add_zero,hAt] using h
  · intro s hs t
    have h := hE.2 (s,(t : ℝ)) t.property hs
    change dist (stripMap (U.map x) (s,(t : ℝ))) (stripMap v.map (s-ℓ,(t : ℝ)-0)) < ε at h
    simpa only [hMap,sub_zero,hAt] using h
  · intro s hs t
    have h := (hC (s,(t : ℝ)) t.property hs).2.2
    simpa only [hMap,hAt,hStationary] using h

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_native_cylindrical_forward_sequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_native_cylindrical_forward_sequence

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_native_cylindrical_forward_all_long' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_native_cylindrical_forward_all_long

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_native_cylindrical_forward_physical_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.selected_native_cylindrical_forward_physical_limits
