module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedNativeCoefficients
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNativeEnergy

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJetsSelected
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation

/-! The exact original selected cylindrical branch produces genuine
smooth finite-energy native strips at every sufficiently large neck.
The entire normalized completed source remains identified. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 CoefficientAssembly
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations
open JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000

section RetainedNativeFamily

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local instance selectedNativeFamilyFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(Square,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ PL)
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ PR)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (eL eR : E ≃L[ℝ] E)
  (B : Bool → Submodule ℝ E)

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ S T eL eR B ℓ)
local notation "Dom" ℓ:max => (StripW1p δ (P ℓ) 4)
local notation "Target" => (StripLp (E := E) 4)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem nativeFamily_retainedValue_norm_le
    {planes : Bool → ℝ → Submodule ℝ E}
    (U : SpatialStripTube I (M := M) δ planes) (x : StripW1p δ planes 4)
    (V : ℝ) (hV : ‖U.fullBoundedValue‖ ≤ V) :
    ‖U.fullBoundedValue x‖ ≤ V * ‖x‖ :=
  (U.fullBoundedValue.le_opNorm x).trans (mul_le_mul_of_nonneg_right hV (norm_nonneg _))

/-- Exact native strips supplied by the retained physical correction. -/
@[expose] def RetainedCylindricalPhysicalNativeFamily
    (F₀ F₁ : Feat × E → E) (ρ : ℝ)
    (middle : ℝ → Point →ᵇ TimedJet) (offset : ℝ → Target)
    (coeff : ℝ → Lp (E × E × E →L[ℝ] E) ∞ ν)
    (L R : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (Mnorm r Kvalue : ℝ) {lower upper : Set M}
    (input output : HamiltonianChord A lower upper) : Prop :=
    ∀ᶠ ℓ in atTop,
      let Λ := cylindricalPhysicalPhase (planes := P ℓ) L R hδ ℓ eL eR
      ∃ (U : SpatialStripTube I (M := M) δ (P ℓ))
        (E₀ : Dom ℓ → Target) (D : Dom ℓ →L[ℝ] Target)
        (Sq : Target →L[ℝ] Dom ℓ) (x : Dom ℓ) (g : Strip A input output),
        RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U (middle ℓ) (offset ℓ) E₀ D (coeff ℓ) ∧
        g.map = U.map x ∧ x ∈ U.region ∧ x ∈ closedBall 0 r ∧ Λ x = 0 ∧ E₀ x = 0 ∧ ‖x‖ ≤ 2*Mnorm*‖offset ℓ‖ ∧
        D.comp Sq = ContinuousLinearMap.id ℝ Target ∧ Sq.range = Λ.ker ∧ ‖Sq‖ ≤ Mnorm ∧
        (∀ y ∈ U.region, ‖U.fullBoundedValue y‖ < ρ/2 →
          ‖JainFirst.StripGluing.remainder E₀ D y‖ ≤ (2*Kvalue)*‖U.fullBoundedValue y‖*‖y‖) ∧
        ∀ y ∈ closedBall 0 r, Λ y = 0 → E₀ y = 0 → y = x

end RetainedNativeFamily

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
set_option quotPrecheck false in
local notation "nativeForm" D:max => (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

local instance indexTwoBoundarySelectedNativeStripExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
local notation "inc" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "fam" => (family D j₀ j₁ hRange₀ hRange₁ selection)
set_option quotPrecheck false in
local notation "pOf" u:max => (cobordismFixedBoundaryTracePlanes j₀ j₁ (Strip.map u) ((fam) (u)).frame.frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u))
set_option quotPrecheck false in
local notation "feat" u:max => (cobordismFixedBoundaryFeature inc (Strip.map u) ((fam) (u)).frame.matrix)
set_option quotPrecheck false in
local notation "Pcert" u:max => (MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u ((fam) (u)).frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u) ((fam) (u)).reference)

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Target" => StripLp (E := Fibre) 4
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ ν
local notation "Features" => CobordismFixedBoundaryFeatures Fibre Ambient
local notation "PairFeature" => Features × Features × ℝ
local notation "TimedJet" => ℝ × (PairFeature × (Point →L[ℝ] PairFeature))

theorem exists_selected_original_cylindrical_correctedStrip_family
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input middle output : HamiltonianChord A L₀ L₁}
    (u : Strip A middle output) (v : Strip A input middle)
    (huN : u.Nonstationary) (hvN : v.Nonstationary)
    (huOne : (fam u).reference.linearization.index = 1)
    (hvOne : (fam v).reference.linearization.index = 1)
    (hSigned : ∀ {i o : HamiltonianChord A L₀ L₁} (w : Strip A i o)
      (C : CobordismFixedBoundarySpatialSectionData A (fam w).tube δ (pOf w)),
      Surjective C.linearization → ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 (pOf w) 4 (stripDirectionalSymbol C.centreSymbol a)).IsFredholm ∧
        ∃ Q : Target →L[ℝ] StripW1p 0 (pOf w) 4,
          (stripJetOperator 0 (pOf w) 4 (stripDirectionalSymbol C.centreSymbol a)).comp Q =
            ContinuousLinearMap.id ℝ _)
    (ψ : PartialDiffeomorph (Iₘ D) 𝓘(ℝ,Fibre) (Xₘ D) Fibre ∞)
    (hx : middle.val chordStart ∈ ψ.source) (hZeroψ : ψ (middle.val chordStart) = 0)
    (B : Bool → Submodule ℝ Fibre)
    (hFlat : ∀ d, ψ.toOpenPartialHomeomorph.IsImage (if d then range j₁ else range j₀) (B d))
    (mid : Symbol)
    (hMid : ∀ᵐ z ∂ν, ∀ j : Fibre × Fibre × Fibre, mid z j = j.2.1 +
      cobordismFixedBoundary_endComplex A ψ (z.2,0) j.2.2 - stripWeightLogDerivative δ z.1 • j.1)
    (hMidInv : (stripJetOperator 0 (fun side _ ↦ B side) 4 mid).IsInvertible)
    (hσ : (nativeForm D).IsNondegenerate)
    (hLag₀ : hσ.IsLagrangianEmbedding I₀ (j₀ : N₀ → Xₘ D))
    (hLag₁ : hσ.IsLagrangianEmbedding I₁ (j₁ : N₁ → Xₘ D))
    (hdim₀ : 2 * Module.finrank ℝ B₀ = Module.finrank ℝ Fibre)
    (hdim₁ : 2 * Module.finrank ℝ B₁ = Module.finrank ℝ Fibre) :
    ∃ (C₀ : CobordismFixedBoundarySpatialSectionData A (fam u).tube δ (pOf u))
      (C₁ : CobordismFixedBoundarySpatialSectionData A (fam v).tube δ (pOf v))
      (eL eR : Fibre ≃L[ℝ] Fibre) (O₀ : Set Ambient) (ν₀ : Ambient → Xₘ D)
      (O₁ : Set Ambient) (ν₁ : Ambient → Xₘ D) (rChart ρ rad Mnorm Kvalue : ℝ)
      (K₀ K₁ : InteriorPhaseTest Fibre) (m : ℝ → Point →ᵇ TimedJet)
      (off : ℝ → Target) (coeff : ℝ → Symbol),
      let f₀ := FeatureReadout.readout inc j₀ j₁ u.map (fam u).frame.matrix (fam u).tube ψ ν₀
      let f₁ := FeatureReadout.readout inc j₀ j₁ v.map (fam v).frame.matrix (fam v).tube ψ ν₁
      let U₀ := FeatureReadout.domain inc j₀ j₁ u.map (fam u).frame.matrix (fam u).tube ψ ν₀ O₀
      let U₁ := FeatureReadout.domain inc j₀ j₁ v.map (fam v).frame.matrix (fam v).tube ψ ν₁ O₁
      (Pcert u) C₀ ∧ (Pcert v) C₁ ∧ 0 < ρ ∧ 0 < rad ∧ 0 < Mnorm ∧ 0 ≤ Kvalue ∧
      Tendsto off atTop (𝓝 0) ∧
      (∫ z, K₀.cutoff z * K₀.covector
        (cobordismFixedBoundary_longitudinalField u.map (fam u).frame.frame z) ∂ν) = 1 ∧
      (∫ z, K₁.cutoff z * K₁.covector
        (cobordismFixedBoundary_longitudinalField v.map (fam v).frame.frame z) ∂ν) = 1 ∧
      ball (0 : Fibre) rChart ⊆ ψ.target ∧
      IsOpen U₀ ∧ IsOpen U₁ ∧ ContDiffOn ℝ ∞ f₀ U₀ ∧ ContDiffOn ℝ ∞ f₁ U₁ ∧
      (∀ q x, x ∈ ball (0 : Fibre) (fam u).tube.radius → f₀ ((feat u) q,x) = ψ ((fam u).tube.tube (q,x))) ∧
      (∀ q x, x ∈ ball (0 : Fibre) (fam v).tube.radius → f₁ ((feat v) q,x) = ψ ((fam v).tube.tube (q,x))) ∧
      (∀ q x, x ∈ ball (0 : Fibre) (fam u).tube.radius → ((feat u) q,x) ∈ U₀ → (fam u).tube.tube (q,x) ∈ ψ.source) ∧
      (∀ q x, x ∈ ball (0 : Fibre) (fam v).tube.radius → ((feat v) q,x) ∈ U₁ → (fam v).tube.tube (q,x) ∈ ψ.source) ∧
      MapsTo eL (ball (0 : Fibre) ρ) (ball 0 C₀.S.radius ∩ ball 0 (fam u).tube.radius) ∧
      MapsTo eR (ball (0 : Fibre) ρ) (ball 0 C₁.S.radius ∩ ball 0 (fam v).tube.radius) ∧
      ∃ (N : CompactNeckBall (feat u) (feat v) f₀ f₁ U₀ U₁ eL eR
          (fam u).tube.radius (fam v).tube.radius rChart),
        ρ ≤ N.radius ∧
        RetainedCylindricalPhysicalNativeFamily C₀ C₁ ψ eL eR B f₀ f₁ ρ m off coeff
          K₀ K₁ hReg.1.le Mnorm rad Kvalue input output := by
  obtain ⟨C₀,C₁,eL,eR,O₀,ν₀,O₁,ν₁,rChart,ρ,rad,Mnorm,Kvalue,K₀,K₁,m,off,coeff,hC₀,hC₁,hρ,hRad,hM,hKvalue,
    hOff,hKL,hKR,hChart,hU₀,hU₁,hF₀,hF₁,hRead₀,hRead₁,hSource₀,hSource₁,hRad₀,hRad₁,N,hρN,hWeakFamily⟩ :=
    exists_selected_original_cylindrical_correctedWeak_family D j₀ j₁ hRange₀ hRange₁ selection
      hZero hηr hReg u v huN hvN huOne hvOne hSigned ψ hx hZeroψ B hFlat mid hMid hMidInv
  let hδ := hReg.1
  let f₀ := FeatureReadout.readout inc j₀ j₁ u.map (fam u).frame.matrix (fam u).tube ψ ν₀
  let f₁ := FeatureReadout.readout inc j₀ j₁ v.map (fam v).frame.matrix (fam v).tube ψ ν₁
  let p₀ := lower_mem_range D j₀ hRange₀ u
  let p₁ := upper_mem_range D j₁ hRange₁ u
  let q₀ := lower_mem_range D j₀ hRange₀ v
  let q₁ := upper_mem_range D j₁ hRange₁ v
  have hRadLeft : MapsTo eL (ball (0 : Fibre) ρ) (ball 0 (fam u).tube.radius) :=
    fun _ hz ↦ (hRad₀ hz).2
  have hRadRight : MapsTo eR (ball (0 : Fibre) ρ) (ball 0 (fam v).tube.radius) :=
    fun _ hz ↦ (hRad₁ hz).2
  have hPair := eventually_retained_neckTube_exact_pairCoefficients p₀ p₁ q₀ q₁ C₀ C₁ ψ eL eR B N
    u.smooth v.smooth hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart hZero hρN hRad₀ hRad₁
  have hCoeff := eventually_retained_neckTube_pairCoefficients_smooth p₀ p₁ q₀ q₁ C₀ C₁ ψ eL eR B N
    u.smooth v.smooth hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart hρN
    (fun _ hz ↦ (hRad₀ hz).1) (fun _ hz ↦ (hRad₁ hz).1)
  have hLocal := eventually_retained_neckTube_value_smooth_of_physical p₀ p₁ q₀ q₁ C₀ C₁ ψ eL eR B N
    u.smooth v.smooth hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart hρN hRadLeft hRadRight
  have hTrace := retained_neckTube_mem_actual_trace p₀ p₁ q₀ q₁ C₀ C₁ ψ eL eR B N
    hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart hFlat hρN hRadLeft hRadRight
  let C : AmbientGeometry (A := Ambient) A := {
    inclusion := inc
    inclusion_smooth := (inc).contMDiff
    domain := C₀.O
    domain_open := C₀.O_open
    inclusion_mem := fun y ↦ C₀.ambientInclusion (mem_range_self y)
    normalize := C₀.normalize
    normalize_smooth := C₀.normalize_smooth
    normalize_inclusion := C₀.normalize_left
    ambientJ := spatialAmbientStructure inc C₀.normalize A.complexStructure
    ambientJ_smooth := contDiffOn_spatialAmbientStructure inc C₀.normalize A.complexStructure
      C₀.O_open (inc).contMDiff C₀.normalize_smooth
    ambientJ_inclusion := fun t y v ↦ spatialAmbientStructure_apply_inclusion inc C₀.normalize A.complexStructure
      C₀.O_open (inc).contMDiff C₀.normalize_smooth (fun y _ ↦ C₀.ambientInclusion (mem_range_self y))
      C₀.normalize_left t y v
    ambientX := fun _ ↦ 0
    ambientX_smooth := contDiffOn_const
    ambientX_inclusion := fun t y ↦ by
      rw [show (fun z ↦ A.hamiltonian (t,z)) = fun _ ↦ 0 from funext (hZero t),
        SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,map_zero]
  }
  have hL₂ := memLp_selectedCylindrical_feature_longitudinal_two inc u.map (fam u).frame
    u.smooth (show 0 < r from (fam u).profile_rate ▸ (fam u).profile.rate_pos)
    (fun d ↦ by simpa only [(fam u).profile_rate] using (fam u).profile.readout d)
    (fun d ↦ by simpa only [(fam u).profile_rate] using (fam u).profile.matrix d)
  have hR₂ := memLp_selectedCylindrical_feature_longitudinal_two inc v.map (fam v).frame
    v.smooth (show 0 < r from (fam v).profile_rate ▸ (fam v).profile.rate_pos)
    (fun d ↦ by simpa only [(fam v).profile_rate] using (fam v).profile.readout d)
    (fun d ↦ by simpa only [(fam v).profile_rate] using (fam v).profile.matrix d)
  obtain ⟨V,hV,hVal⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm (I := Iₘ D)
    (M := Xₘ D) δ hδ.le
  have ht : Tendsto (fun ℓ ↦ (V*(2*Mnorm))*‖off ℓ‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero,mul_zero] using hOff.norm.const_mul (V*(2*Mnorm))
  have hSmall := ht.eventually_lt_const hρ
  refine ⟨C₀,C₁,eL,eR,O₀,ν₀,O₁,ν₁,rChart,ρ,rad,Mnorm,Kvalue,K₀,K₁,m,off,coeff,hC₀,hC₁,hρ,hRad,hM,hKvalue,hOff,
    hKL,hKR,hChart,hU₀,hU₁,hF₀,hF₁,hRead₀,hRead₁,hSource₀,hSource₁,hRad₀,hRad₁,N,hρN,?_⟩
  unfold RetainedCylindricalPhysicalWeakFamily at hWeakFamily
  unfold RetainedCylindricalPhysicalNativeFamily
  filter_upwards [hWeakFamily,hPair,hCoeff,hLocal,hTrace,hSmall] with ℓ hW hP hCoeff hLocal hTrace hSmall
  obtain ⟨U,E₀,D₀,Sq,x,hPacket,hx,hxRad,hPhase,hZeroE,hNorm,hSq,hRangeSq,hNormSq,hValueRem,hUnique⟩ := hW
  have hPacket' := hPacket
  obtain ⟨hRadU,hTube,_,_,_,_,_,_,_,_,_,_,_⟩ := hPacket'
  let Jc := cobordismFixedBoundary_endComplex A ψ
  let Λ := compactChordSplice f₀ f₁ eL eR
  let β := stitchedCoefficientBackground (Z := TimedJet) (shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets Fibre Ambient) C₀.background ℓ) (m ℓ)
    (shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets Fibre Ambient) C₁.background (-ℓ))
  let J := stitchedCoefficient (exteriorPrincipal eL C₀.principal) (TimedCoefficients.principal Λ Jc)
    (exteriorPrincipal eR C₁.principal)
  let Z := stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual) (TimedCoefficients.zeroth Λ Jc)
    (exteriorZeroth eR C₁.zerothResidual)
  have hRead := hLocal U x hx hRadU hTube
  have hTraceTube : ∀ side s, ∀ b ∈ ball (0 : Fibre) U.radius,
      b ∈ DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B ℓ side s →
      U.tube ((s,if side then 1 else 0),b) ∈ (if side then range j₁ else range j₀) := by
    rw [hRadU,hTube]
    exact hTrace
  have hSide (side : Bool) (s : ℝ) :
      stripMap (U.map x) (s,if side then 1 else 0) ∈ (if side then range j₁ else range j₀) :=
    U.stripMap_mem_originalTrace_of_region hδ.le hx (fun side ↦ if side then range j₁ else range j₀)
      hTraceTube side s
  have hValSmall : ‖U.fullBoundedValue x‖ < ρ := by
    calc
      _ ≤ V*‖x‖ := nativeFamily_retainedValue_norm_le U x V (hVal _ U)
      _ ≤ V*(2*Mnorm*‖off ℓ‖) := mul_le_mul_of_nonneg_left hNorm hV.le
      _ = (V*(2*Mnorm))*‖off ℓ‖ := by ring
      _ < ρ := hSmall
  have hCeq : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : Fibre) ρ,
      J (β w,x) = U.pairPrincipalInFrame A w x ∧ Z (β w,x) = U.pairZerothResidualInFrame A w x :=
    fun w hw x hx ↦ hP U (m ℓ) (off ℓ) E₀ D₀ (coeff ℓ) hPacket w hw x (by rwa [hRadU])
  obtain ⟨hJ,hZ⟩ := hCoeff U (m ℓ) (off ℓ) E₀ D₀ (coeff ℓ) hPacket
  have hWeak := retainedEquationAt_zero_isWeakCauchyRiemannOn C₀ C₁ ψ eL eR B f₀ f₁ ℓ ρ U
    (m ℓ) (off ℓ) E₀ D₀ (coeff ℓ) hPacket hδ.le x hx hZeroE
  obtain ⟨hξ,hPhysical,_,_,hEq⟩ := cylindrical_completedWeakZero_regular_of_localReadbacks C U
    hσ j₀ j₁ hLag₀ hLag₁ hdim₀ hdim₁ (fun w v ↦ J (β w,v)) (fun w v ↦ Z (β w,v)) ρ hρ
    (by rw [hRadU]) hJ hZ hCeq hδ.le x hx hValSmall hWeak (hSide false) (hSide true) hRead
  have hds := memLp_cylindricalSplice_ambient_longitudinal_two inc C₀ C₁ u.smooth v.smooth ψ eL eR ℓ U
    hTube (by rw [hRadU]; exact hRadLeft) (by rw [hRadU]; exact hRadRight) hδ x hx hξ hPhysical hL₂ hR₂
  have hTL : ∀ side s, ∀ b ∈ ball (0 : Fibre) U.radius,
      b ∈ DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B ℓ side s →
      U.tube ((s,if side then 1 else 0),b) ∈ (if side then L₁ else L₀) := by
    intro side s b hb hp
    simpa only [hRange₀,hRange₁] using hTraceTube side s b hb hp
  obtain ⟨g,hg⟩ := cylindricalSplice_nativeStrip_of_geometricReadback u v C₀.S C₁.S U x hx hδ.le
    ψ eL eR ℓ hTube hC₀.centre hC₁.centre hTL hPhysical hEq inc C₀.normalize C₀.O_open
    C₀.normalize_smooth C₀.ambientInclusion C₀.normalize_left hds
  exact ⟨U,E₀,D₀,Sq,x,g,hPacket,hg,hx,hxRad,hPhase,hZeroE,hNorm,hSq,hRangeSq,hNormSq,hValueRem,hUnique⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_original_cylindrical_correctedStrip_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_original_cylindrical_correctedStrip_family
