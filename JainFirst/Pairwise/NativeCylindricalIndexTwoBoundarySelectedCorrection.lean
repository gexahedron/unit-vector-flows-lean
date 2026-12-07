module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedEquation
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedMiddleComparison
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedPhysicalPatches
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCorrectedFamily

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJetsSelected
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJets
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation

/-! The selected original two-level pair, with the original signed
operator inverses and middle inverse from the same before-datum chooser,
has actual small completed zeros in its physical two-phase slice. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 CoefficientAssembly
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 100000

section RetainedWeakFamily

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local instance selectedWeakFamilyFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- Exact eventually corrected weak solutions in the retained physical slice. -/
@[expose] def RetainedCylindricalPhysicalWeakFamily
    (F₀ F₁ : Feat × E → E) (ρ : ℝ)
    (middle : ℝ → Point →ᵇ TimedJet) (offset : ℝ → Target)
    (coeff : ℝ → Lp (E × E × E →L[ℝ] E) ∞ ν)
    (L R : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (Mnorm r Kvalue : ℝ) : Prop :=
    ∀ᶠ ℓ in atTop,
      let Λ := cylindricalPhysicalPhase (planes := P ℓ) L R hδ ℓ eL eR
      ∃ (U : SpatialStripTube I (M := M) δ (P ℓ))
        (E₀ : Dom ℓ → Target) (D : Dom ℓ →L[ℝ] Target)
        (Sq : Target →L[ℝ] Dom ℓ) (x : Dom ℓ),
        RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U (middle ℓ) (offset ℓ) E₀ D (coeff ℓ) ∧
        x ∈ U.region ∧ x ∈ closedBall 0 r ∧ Λ x = 0 ∧ E₀ x = 0 ∧ ‖x‖ ≤ 2*Mnorm*‖offset ℓ‖ ∧
        D.comp Sq = ContinuousLinearMap.id ℝ Target ∧ Sq.range = Λ.ker ∧ ‖Sq‖ ≤ Mnorm ∧
        (∀ y ∈ U.region, ‖U.fullBoundedValue y‖ < ρ/2 →
          ‖JainFirst.StripGluing.remainder E₀ D y‖ ≤ (2*Kvalue)*‖U.fullBoundedValue y‖*‖y‖) ∧
        ∀ y ∈ closedBall 0 r, Λ y = 0 → E₀ y = 0 → y = x

end RetainedWeakFamily

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
set_option quotPrecheck false in
local notation "nativeForm" D:max => (JainFirst.Pairwise.GraphTrace.nativeLiftedCollarForm.prod (sphereProductForm D))

local instance indexTwoBoundarySelectedCorrectionExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- Keep the one original selected section, phase probes, chart, raw
symbol, tube and geometry in the result. Long-neck corrected zeros are
in the fixed physical slice, have shrinking norm, and are unique there
on one constant ball. This is a forward construction in the completed
source; it does not yet assert a smooth native strip or collar. -/
theorem exists_selected_original_cylindrical_correctedWeak_family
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
    (hMidInv : (stripJetOperator 0 (fun side _ ↦ B side) 4 mid).IsInvertible) :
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
        RetainedCylindricalPhysicalWeakFamily C₀ C₁ ψ eL eR B f₀ f₁ ρ m off coeff
          K₀ K₁ hReg.1.le Mnorm rad Kvalue := by
  obtain ⟨C₀,C₁,eL,eR,O₀,ν₀,O₁,ν₁,rChart,hC₀,hReg₀,hC₁,hReg₁,hrChart,hChart,hU₀,hU₁,
    hF₀,hF₁,hRead₀,hRead₁,hSource₀,hSource₁,N,hPack⟩ :=
    exists_selected_original_cylindrical_preglue_equation D j₀ j₁ hRange₀ hRange₁ selection
      hZero hηr hReg u v ψ hx hZeroψ B
  let hδ := hReg.1.le
  let f₀ := FeatureReadout.readout inc j₀ j₁ u.map (fam u).frame.matrix (fam u).tube ψ ν₀
  let f₁ := FeatureReadout.readout inc j₀ j₁ v.map (fam v).frame.matrix (fam v).tube ψ ν₁
  obtain ⟨ρ,m,off,coeff,hρ,hρN,hRad₀,hRad₁,hOff,hLong,hEq⟩ :=
    exists_retained_neck_equationFamily C₀ C₁ ψ eL eR B N hPack
  obtain ⟨K,trim,hK,_,hKF,hKM⟩ :=
    exists_selected_compact_growingNeck_timedJets D j₀ j₁ hRange₀ hRange₁ selection hZero u v N
  have hZeroTarget : (0 : Fibre) ∈ ψ.target := hZeroψ ▸ ψ.map_source hx
  have hStationary : ∀ ε > (0 : ℝ), ∃ T ≥ (0 : ℝ), ∀ ℓ z, z ∈ openStrip → |z.1| ≤ ℓ-T →
      dist (TimedCoefficients.timedCentreModel (compactChordSplice f₀ f₁ eL eR)
        (cobordismFixedBoundary_endComplex A ψ)
        (GrowingJets.actualTimedJet (cobordismFixedBoundary_physicalFeatures inc u.map (fam u).frame.matrix)
          (cobordismFixedBoundary_physicalFeatures inc v.map (fam v).frame.matrix) ℓ z))
        (cobordismFixedBoundary_endComplex A ψ (z.2,0),0,1,0) < ε := by
    intro ε hε
    obtain ⟨T,hT,hApprox⟩ := exists_selected_actual_timedCentre_close D j₀ j₁ hRange₀ hRange₁ selection
      hZero u v N ψ hx hZeroψ hChart hε
    exact ⟨T,hT,fun ℓ z hz hLen ↦ (hApprox ℓ z hz hLen).2⟩
  let p₀ := lower_mem_range D j₀ hRange₀ u
  let p₁ := upper_mem_range D j₁ hRange₁ u
  let q₀ := lower_mem_range D j₀ hRange₀ v
  let q₁ := upper_mem_range D j₁ hRange₁ v
  obtain ⟨B₀',hB₀',B₁',hB₁',hPatches⟩ :=
    exists_retained_neck_physicalPatches p₀ p₁ q₀ q₁ C₀ C₁ ψ eL eR B N
      u.smooth v.smooth hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart hZeroTarget hFlat
      hδ hρ hρN hRad₀ hRad₁ K trim hK hKF hKM hStationary m off coeff hLong hEq mid hMid
  have haL : |-δ| ≤ δ := by rw [abs_neg,abs_of_nonneg hδ]
  have haR : |δ| ≤ δ := by rw [abs_of_nonneg hδ]
  obtain ⟨hFinL,hRankL,QL,l,KL,hQL,_,hl,hL,_,hKL⟩ :=
    exists_selected_cylindrical_directionalKernel_phase D j₀ j₁ hRange₀ hRange₁ selection hδ
      u C₀ hC₀ huN huOne (hSigned u C₀ hReg₀) (-δ) haL
  obtain ⟨hFinR,hRankR,QR,rr,KR,hQR,_,hrr,hR,_,hKR⟩ :=
    exists_selected_cylindrical_directionalKernel_phase D j₀ j₁ hRange₀ hRange₁ selection hδ
      v C₁ hC₁ hvN hvOne (hSigned v C₁ hReg₁) δ haR
  let left := stripDirectionalSymbol C₀.centreSymbol (-δ)
  let right := stripDirectionalSymbol C₁.centreSymbol δ
  obtain ⟨Q,hQ,hFinite,hRank⟩ := exists_cylindricalSplice_threeLocalInverses (pOf u) (pOf v) B
    left mid right QL QR hQL hQR hMidInv hFinL hFinR hRankL hRankR
  let ξL := cobordismFixedBoundary_longitudinalField u.map (fam u).frame.frame
  let ξR := cobordismFixedBoundary_longitudinalField v.map (fam v).frame.frame
  have hξL : ContDiffOn ℝ ∞ ξL openStrip :=
    (contDiffOn_cobordismFixedBoundary_longitudinalField inc u.map (fam u).frame u.smooth).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hξR : ContDiffOn ℝ ∞ ξR openStrip :=
    (contDiffOn_cobordismFixedBoundary_longitudinalField inc v.map (fam v).frame v.smooth).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  let : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
  obtain ⟨Mnorm,hM,hSlice⟩ := exists_eventually_cylindricalSplice_phaseInverse_of_physicalPatches
    ψ C₀.S C₁.S eL eR B coeff left mid right Q hQ hFinite hRank.le hLong B₀' B₁' hB₀' hB₁' hPatches
    l rr ξL ξR hξL hξR hL hR hl hrr KL KR hδ hKL hKR
  obtain ⟨C,rad,Kvalue,hC,hRad,hKvalue,hSmall,hQuad⟩ := exists_retained_neck_uniform_quadratic C₀ C₁ ψ eL eR B N
    hChart hδ hρ hρN (fun _ hz ↦ (hRad₀ hz).1) (fun _ hz ↦ (hRad₁ hz).1) K trim hK hKF hKM
    Mnorm hM.le
  refine ⟨C₀,C₁,eL,eR,O₀,ν₀,O₁,ν₁,rChart,ρ,rad,Mnorm,Kvalue,KL,KR,m,off,coeff,hC₀,hC₁,hρ,hRad,hM,hKvalue,
    hOff,hKL,hKR,hChart,hU₀,hU₁,hF₀,hF₁,hRead₀,hRead₁,hSource₀,hSource₁,hRad₀,hRad₁,N,hρN,?_⟩
  unfold RetainedCylindricalPhysicalWeakFamily
  exact eventually_retainedNeck_physicalSlice_correction C₀ C₁ ψ eL eR B f₀ f₁ ρ m off coeff
    KL KR hδ Mnorm C rad Kvalue hM.le hC hRad hSmall hOff hEq
    (hSlice.mono fun _ h ↦ by
      obtain ⟨Q,hDQ,hRange,_,_,_,hBound⟩ := h
      exact ⟨Q,hDQ,hRange,hBound⟩) hQuad

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_original_cylindrical_correctedWeak_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_original_cylindrical_correctedWeak_family
