module
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardNativeSequence
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedNativeStrip
public import JainFirst.Native.BlockF2WeightGauge
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryOriginalPhaseTest
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedEquation
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJetsSelected

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The very same selected forward real-length packets now recover
actual nonstationary, full-index-two native strips of the exact signed
class for every sufficiently long real length. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 CoefficientAssembly
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined JainFirst.Pairwise.GraphTrace
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations
open JainFirst.NativePairedCompletedZero

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

section ClassifiedNativeFamily

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local instance classifiedNativeFamilyFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- The same retained native correction packets with a proved property of each actual strip. -/
@[expose] def RetainedCylindricalPhysicalClassifiedFamily
    (F₀ F₁ : Feat × E → E) (ρ : ℝ)
    (middle : ℝ → Point →ᵇ TimedJet) (offset : ℝ → Target)
    (coeff : ℝ → Lp (E × E × E →L[ℝ] E) ∞ ν)
    (L R : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (Mnorm r Kvalue : ℝ) {lower upper : Set M}
    (input output : HamiltonianChord A lower upper) (Q : Strip A input output → Prop) : Prop :=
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
        Q g ∧
        ∀ y ∈ closedBall 0 r, Λ y = 0 → E₀ y = 0 → y = x


private theorem forwardFamily_classify_packets
    (F₀ F₁ : Feat × E → E) (ρ : ℝ)
    (middle : ℝ → Point →ᵇ TimedJet) (offset : ℝ → Target)
    (coeff : ℝ → Lp (E × E × E →L[ℝ] E) ∞ ν)
    (L R : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (Mnorm r Kvalue : ℝ) {lower upper : Set M}
    (input output : HamiltonianChord A lower upper) (Q : Strip A input output → Prop)
    (hFamily : RetainedCylindricalPhysicalNativeFamily C₀ C₁ ψ eL eR B F₀ F₁ ρ middle offset coeff
      L R hδ Mnorm r Kvalue input output)
    (hLong : ∀ᶠ ℓ in atTop,
      ∀ (U : SpatialStripTube I (M := M) δ (P ℓ))
        (E₀ : Dom ℓ → Target) (D : Dom ℓ →L[ℝ] Target) (x : Dom ℓ) (g : Strip A input output),
        (RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ ℓ ρ U (middle ℓ) (offset ℓ) E₀ D (coeff ℓ) ∧
          g.map = U.map x ∧ x ∈ U.region ∧ ‖x‖ ≤ 2*Mnorm*‖offset ℓ‖) → Q g) :
    RetainedCylindricalPhysicalClassifiedFamily C₀ C₁ ψ eL eR B F₀ F₁ ρ middle offset coeff
      L R hδ Mnorm r Kvalue input output Q := by
  unfold RetainedCylindricalPhysicalNativeFamily at hFamily
  unfold RetainedCylindricalPhysicalClassifiedFamily
  filter_upwards [hFamily,hLong] with ℓ hFamily hLong
  obtain ⟨U,E₀,D₀,Sq,x,g,hP,hg,hx,hxRad,hPhase,hZeroE,hNorm,hSq,hRangeSq,hNormSq,hValueRem,hUnique⟩ := hFamily
  exact ⟨U,E₀,D₀,Sq,x,g,hP,hg,hx,hxRad,hPhase,hZeroE,hNorm,hSq,hRangeSq,hNormSq,hValueRem,
    hLong U E₀ D₀ x g ⟨hP,hg,hx,hNorm⟩,hUnique⟩

end ClassifiedNativeFamily

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

local instance indexTwoBoundaryForwardFamilyExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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

/-- The selected original nonlinear zero construction supplies real
collar *candidates* at all long lengths, without a new cap/weight, new
nonlinear chart or a second choice of probes. This upgrades their
literal native readback to full index, energy and signed class, not
yet to continuity or local quotient exhaustivity of these candidates. -/
theorem exists_selected_original_cylindrical_indexTwo_forward_family
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hClosed₀ : IsClosed L₀) (hClosed₁ : IsClosed L₁)
    (hZero : ∀ t x, A.hamiltonian (t,x) = 0) (hηr : η ≤ r)
    {δ : ℝ} (hReg : AllStripsRegular D j₀ j₁ hRange₀ hRange₁ selection δ)
    {input middle output : HamiltonianChord A L₀ L₁}
    (hDistinct : input ≠ output)
    (hTrans : ∀ (c : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = c.val chordStart → j₁ p₁ = c.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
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
        (∀ ε > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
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
              dist (w.map (stripParameter s,t)) (middle.val t) < ε)) ∧
        RetainedCylindricalPhysicalClassifiedFamily C₀ C₁ ψ eL eR B f₀ f₁ ρ m off coeff
          K₀ K₁ hReg.1.le Mnorm rad Kvalue input output
          (fun g ↦ g.polygonClass = u.polygonClass + v.polygonClass ∧ g.energy = u.energy+v.energy ∧
            levelIndex D j₀ j₁ hRange₀ hRange₁ selection g = 2 ∧ g.Nonstationary) := by
  obtain ⟨C₀,C₁,eL,eR,O₀,ν₀,O₁,ν₁,rChart,ρ,rad,Mnorm,Kvalue,K₀,K₁,m,off,coeff,hC₀,hC₁,hρ,hRad,hM,hKvalue,
    hOff,hKL,hKR,hChart,hU₀,hU₁,hF₀,hF₁,hRead₀,hRead₁,hSource₀,hSource₁,hRad₀,hRad₁,N,hρN,hFamily⟩ :=
    exists_selected_original_cylindrical_correctedStrip_family D j₀ j₁ hRange₀ hRange₁ selection
      hZero hηr hReg u v huN hvN huOne hvOne hSigned ψ hx hZeroψ B hFlat mid hMid hMidInv
      hσ hLag₀ hLag₁ hdim₀ hdim₁
  have hLag₀' : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀ := hLag₀
  have hLag₁' : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁ := hLag₁
  have hLong := selected_native_cylindrical_forward_all_long D j₀ j₁ hRange₀ hRange₁ selection
    hEI hZero hClosed₀ hClosed₁ hLag₀' hLag₁' hTrans u v huOne hvOne hDistinct hReg.1.le C₀ C₁
    ψ hx hZeroψ eL eR B N hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart
    (ρ := ρ) (Mnorm := Mnorm) m off coeff hOff
  have hPhysical := selected_native_cylindrical_forward_physical_limits D j₀ j₁ hRange₀ hRange₁ selection
    hZero u v hReg.1.le C₀ C₁ ψ hx hZeroψ eL eR B N hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁
    hSource₀ hSource₁ hChart (Mnorm := Mnorm) off hOff
  refine ⟨C₀,C₁,eL,eR,O₀,ν₀,O₁,ν₁,rChart,ρ,rad,Mnorm,Kvalue,K₀,K₁,m,off,coeff,hC₀,hC₁,hρ,hRad,hM,hKvalue,
    hOff,hKL,hKR,hChart,hU₀,hU₁,hF₀,hF₁,hRead₀,hRead₁,hSource₀,hSource₁,hRad₀,hRad₁,N,hρN,hPhysical,?_⟩
  exact forwardFamily_classify_packets C₀ C₁ ψ eL eR B _ _ ρ m off coeff K₀ K₁ hReg.1.le
    Mnorm rad Kvalue input output _ hFamily hLong

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_original_cylindrical_indexTwo_forward_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_original_cylindrical_indexTwo_forward_family
