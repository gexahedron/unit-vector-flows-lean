module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardFamily
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardPhysicalGauge
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardGaugePullback
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardPhaseOnto
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardExactInjection
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardRetainedCompactTube
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardExactPacketCorrection
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardCollarEmbedding
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardBrokenTopology
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseExactTape
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePrescribedPhysicalSup
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedNativeCoefficients
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedLocalReadout

import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Floer.StripTopologyCore
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The actual selected native cylindrical collar at one given original
rigid pair. The forward strip and the reverse zero use one chosen
length-indexed tube, derivative, phase-sliced right inverse and
corrected weighted state. At the endpoint the original native
broken convergence agrees with the resulting closed collar topology. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2 CoefficientAssembly
open JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined
open JainFirst.Native.StripAnalysis JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations
open JainFirst.NativePairedCompletedZero
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Unconditional.Gluing JainFirst.Native.Slice.Block
open JainFirst.Pairwise.GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 180000

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => (CobordismFixedBoundaryAmbient (D → UnitSphere))
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))

local instance indexTwoBoundarySelectedCollarExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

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
local notation "pOf" u:max => (cobordismFixedBoundaryTracePlanes j₀ j₁ (Strip.map u) ((fam) (u)).frame.frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u))
set_option quotPrecheck false in
local notation "feat" u:max => (cobordismFixedBoundaryFeature inc (Strip.map u) ((fam) (u)).frame.matrix)
set_option quotPrecheck false in
local notation "Pcert" u:max => (MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u ((fam) (u)).frame
  (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u) ((fam) (u)).reference)

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Target" => (StripLp (E := Fibre) 4)
local notation "Symbol" => (Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ ν)
local notation "Features" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "PairFeature" => (Features × Features × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))

local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

theorem exists_selected_original_cylindrical_indexTwo_closedCollar
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (hMass : ProfileBubbleMass D j₀ j₁ hRange₀ hRange₁ selection)
    {Kwindow : Set (Xₘ D)} (hWindowCompact : IsCompact Kwindow)
    (hWindow : ∀ {i o : HamiltonianChord A L₀ L₁} (z : Strip A i o), range z.map ⊆ Kwindow)
    (hFinite : Finite (HamiltonianChord A L₀ L₁))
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
      (C : CobordismFixedBoundarySpatialSectionData A (fam w).tube δ ((pOf w))),
      Surjective C.linearization → ∀ a : ℝ, |a| ≤ δ →
      (stripJetOperator 0 ((pOf w)) 4 (stripDirectionalSymbol C.centreSymbol a)).IsFredholm ∧
        ∃ Q : Target →L[ℝ] StripW1p 0 ((pOf w)) 4,
          (stripJetOperator 0 ((pOf w)) 4 (stripDirectionalSymbol C.centreSymbol a)).comp Q =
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
    ∃ (L : ℝ) (g : Ioi L → Strip A input output)
      (hNonstat : ∀ ℓ, (g ℓ).Nonstationary),
      Continuous (fun ℓ ↦ (g ℓ).map) ∧
      (∀ ℓ, levelIndex D j₀ j₁ hRange₀ hRange₁ selection (g ℓ) = 2 ∧
        (g ℓ).polygonClass = u.polygonClass+v.polygonClass ∧ (g ℓ).energy = u.energy+v.energy) ∧
      ∃ (O : Set (Floer.StripModuli input output)) (e : Ioi L ≃ₜ O) (ho : IsOpen O),
        (∀ ℓ, (e ℓ).val = stripPoint A input output ⟨g ℓ,hNonstat ℓ⟩) ∧
        let κ := cylindricalOnePairFaceCollars e ho
        IsOpenEmbedding (κ.closedCollar ()) ∧
          ∀ q : ℕ → Floer.StripModuli input output,
            Tendsto (κ.inl ∘ q) atTop (𝓝 (κ.inr ())) ↔ CylindricalNativeBrokenLimit q u v := by
  classical
  let : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
  obtain ⟨C₀,C₁,eL,eR,O₀,ν₀,O₁,ν₁,rChart,ρ,rad,Mnorm,Kvalue,KL,KR,m,off,coeff,hC₀,hC₁,hρ,hRad,hM,hKval,
    hOff,hKL,hKR,hChart,hU₀,hU₁,hF₀,hF₁,hRead₀,hRead₁,hSource₀,hSource₁,hRad₀,hRad₁,N,hρN,hPhysical,hFamily⟩ :=
    exists_selected_original_cylindrical_indexTwo_forward_family D j₀ j₁ hRange₀ hRange₁ selection
      hEI hClosed₀ hClosed₁ hZero hηr hReg hDistinct hTrans u v huN hvN huOne hvOne hSigned
      ψ hx hZeroψ B hFlat mid hMid hMidInv hσ hLag₀ hLag₁ hdim₀ hdim₁
  let hδ := hReg.1.le
  let S := C₀.S
  let T := C₁.S
  let f₀ := FeatureReadout.readout inc j₀ j₁ u.map (fam u).frame.matrix (fam u).tube ψ ν₀
  let f₁ := FeatureReadout.readout inc j₀ j₁ v.map (fam v).frame.matrix (fam v).tube ψ ν₁
  let P (ℓ : ℝ) := DirectSplice.tracePlanes ψ S T eL eR B ℓ
  let Dom (ℓ : ℝ) := StripW1p δ (P ℓ) 4
  let phase (ℓ : ℝ) := cylindricalPhysicalPhase (planes := P ℓ) KL KR hδ ℓ eL eR
  let Frame₀ := (fam u).frame
  let Frame₁ := (fam v).frame
  have hFace {a b : HamiltonianChord A L₀ L₁} (w : Strip A a b) (d : Bool) (t : ChordInterval) :
      w.map ((if d then chordFinish else chordStart),t) =
        w.map ((if d then chordFinish else chordStart),stripTransportMidpoint) := by
    cases d
    · exact (w.atOutput t).trans ((Native.Gluing.chord_constant_of_zeroHamiltonian A hZero b t).trans
        ((Native.Gluing.chord_constant_of_zeroHamiltonian A hZero b stripTransportMidpoint).symm.trans
          (w.atOutput _).symm))
    · exact (w.atInput t).trans ((Native.Gluing.chord_constant_of_zeroHamiltonian A hZero a t).trans
        ((Native.Gluing.chord_constant_of_zeroHamiltonian A hZero a stripTransportMidpoint).symm.trans
          (w.atInput _).symm))
  obtain ⟨Lg,⟨Gauge⟩⟩ := exists_retained_cylindrical_continuousPhysicalSourceGauge
    (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
    (lower_mem_range D j₀ hRange₀ v) (upper_mem_range D j₁ hRange₁ v) C₀ C₁ ψ eL eR B N
    u.smooth v.smooth (fam u).profile.rate_pos (fam v).profile.rate_pos (hFace u) (hFace v)
    (fam u).profile.readout (fam v).profile.readout (fam u).profile.matrix (fam v).profile.matrix
    hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart hFlat
  have htube₀ (w : Point) (v : Fibre) :
      S.tube (w,v) = (fam u).tube.tube ((stripParameter w.1,chordParameter w.2),v) := by
    rw [← S.compactTube_pullback,C₀.compactTube_eq]
  have htube₁ (w : Point) (x : Fibre) :
      T.tube (w,x) = (fam v).tube.tube ((stripParameter w.1,chordParameter w.2),x) := by
    rw [← T.compactTube_pullback,C₁.compactTube_eq]
  obtain ⟨Lmid,hCompact⟩ := exists_retained_neck_compactifiedTube_continuity ψ S T (feat u) (feat v) N
    hU₀ hU₁ hF₀ hF₁
    (contDiffOn_cobordismFixedBoundary_physicalFeatures inc u.map Frame₀ u.smooth)
    (contDiffOn_cobordismFixedBoundary_physicalFeatures inc v.map Frame₁ v.smooth)
    (fam u).tube.radius_pos (fam v).tube.radius_pos
    (fun s z hz ↦ by rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₀]; exact hRead₀ _ _ hz)
    (fun s z hz ↦ by rw [SpatialStripTube.coordinateTube,Function.comp_apply,htube₁]; exact hRead₁ _ _ hz)
    (fun s z hz hmem ↦ by rw [htube₀]; exact hSource₀ _ _ hz hmem)
    (fun s z hz hmem ↦ by rw [htube₁]; exact hSource₁ _ _ hz hmem)
    hChart hρN (fun z hz ↦ (hRad₀ hz).1) (fun z hz ↦ (hRad₁ hz).1)
  obtain ⟨K,trim,hK,_,hKF,hKM⟩ :=
    exists_selected_compact_growingNeck_timedJets D j₀ j₁ hRange₀ hRange₁ selection hZero u v N
  obtain ⟨C,R,_,hC,hR,_,hSmall,hQuad⟩ := exists_retained_neck_uniform_quadratic C₀ C₁ ψ eL eR B N
    hChart hδ hρ hρN (fun _ hz ↦ (hRad₀ hz).1) (fun _ hz ↦ (hRad₁ hz).1) K trim hK hKF hKM Mnorm hM.le
  obtain ⟨V,hV,hVal⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm (I := Iₘ D) (M := Xₘ D) δ hδ
  let d := min (R/8) (ρ/(4*V))
  have hd : 0 < d := lt_min (div_pos hR (by norm_num)) (div_pos hρ (by positivity))
  have hdR : 2*d ≤ R := by linarith [min_le_left (R/8) (ρ/(4*V))]
  have hdSmall : 4*(2*Mnorm)*(4*C)*d ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (min_le_left (R/8) (ρ/(4*V)))
      (by positivity : 0 ≤ 4*(2*Mnorm)*(4*C))
    change 4*(2*Mnorm)*(4*C)*d ≤ _ at hh
    nlinarith only [hh,hSmall]
  have hdV : 2*V*d < ρ := by
    calc
      2*V*d ≤ 2*V*(ρ/(4*V)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = ρ/2 := by field_simp; norm_num
      _ < ρ := by linarith
  have hOffSize : ∀ᶠ ℓ in atTop, 2*Mnorm*‖off ℓ‖ ≤ d/4 := by
    have hLim : Tendsto (fun ℓ ↦ 2*Mnorm*‖off ℓ‖) atTop (𝓝 0) := by
      simpa only [norm_zero,mul_zero] using hOff.norm.const_mul (2*Mnorm)
    exact (hLim.eventually_lt_const (by positivity : 0 < d/4)).mono (fun _ h ↦ h.le)
  have hPhase := eventually_cylindricalPhysicalPhase_surjective P hδ KL KR eL eR hKL hKR
  obtain ⟨Lbase,hBase⟩ := eventually_atTop.1 hFamily
  choose Tube Eq Der Sq x g hG using fun ℓ : Ioi Lbase ↦ hBase ℓ.val ℓ.property.le
  let ℓbase : Ioi Lbase := ⟨Lbase+1,show Lbase < Lbase + 1 from lt_add_of_pos_right Lbase one_pos⟩
  let w (ℓ : ℝ) : Strip A input output := if h : Lbase < ℓ then g ⟨ℓ,h⟩ else g ℓbase
  have hTailPhysical (ε : ℝ) (hε : 0 < ε) : ∀ᶠ ℓ in atTop,
      (∀ s ≤ -1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (u.map (stripParameter (s+ℓ),t)) < ε) ∧
      (∀ s ≥ 1, ∀ t : ChordInterval,
        dist ((w ℓ).map (stripParameter s,t)) (v.map (stripParameter (s-ℓ),t)) < ε) ∧
      (∀ s, |s| ≤ 1 → ∀ t : ChordInterval, dist ((w ℓ).map (stripParameter s,t)) (middle.val t) < ε) := by
    filter_upwards [hPhysical ε hε,eventually_gt_atTop Lbase] with ℓ h hℓ
    let l : Ioi Lbase := ⟨ℓ,hℓ⟩
    obtain ⟨hP,hMap,hRegion,_,_,_,hBound,_⟩ := hG l
    simpa only [w,dite_eq_left hℓ] using h (Tube l) (x l) (g l) hMap hRegion hP.2.1 hBound
  have hPacket : ∀ᶠ ℓ in atTop, ∃ (U : SpatialStripTube (Iₘ D) (M := Xₘ D) δ (P ℓ))
      (s : StripW1p δ (P ℓ) 4), s ∈ U.region ∧ U.tube = DirectSplice.tube ψ S T eL eR ℓ ∧
        (w ℓ).map = U.map s ∧ phase ℓ s = 0 ∧ ‖s‖ ≤ 2*Mnorm*‖off ℓ‖ := by
    filter_upwards [eventually_gt_atTop Lbase] with ℓ hℓ
    let l : Ioi Lbase := ⟨ℓ,hℓ⟩
    obtain ⟨hP,hMap,hRegion,_,hZ,_,hBound,_⟩ := hG l
    exact ⟨Tube l,x l,hRegion,hP.2.1,by simpa only [w,dite_eq_left hℓ] using hMap,hZ,hBound⟩
  obtain ⟨Li,hInject⟩ := cylindrical_forward_exact_phase_injection
    (fam u).tube (fam v).tube S T C₀.compactTube_eq C₁.compactTube_eq ψ eL eR B
    u v rfl rfl huN hvN hDistinct KL KR hKL hKR w hTailPhysical hδ Mnorm off hOff hPacket
  let p₀ := lower_mem_range D j₀ hRange₀ u
  let p₁ := upper_mem_range D j₁ hRange₁ u
  let q₀ := lower_mem_range D j₀ hRange₀ v
  let q₁ := upper_mem_range D j₁ hRange₁ v
  have hPair := eventually_retained_neckTube_exact_pairCoefficients p₀ p₁ q₀ q₁ C₀ C₁ ψ eL eR B N
    u.smooth v.smooth hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart hZero
    hρN hRad₀ hRad₁
  have hLocal := eventually_retained_neckTube_value_smooth_of_physical p₀ p₁ q₀ q₁ C₀ C₁ ψ eL eR B N
    u.smooth v.smooth hU₀ hU₁ hF₀ hF₁ hRead₀ hRead₁ hSource₀ hSource₁ hChart
    hρN (fun _ hz ↦ (hRad₀ hz).2) (fun _ hz ↦ (hRad₁ hz).2)
  have hDefect : ∀ᶠ ℓ in atTop, 2*Mnorm*‖off ℓ‖ ≤ rad := by
    have hLim : Tendsto (fun ℓ ↦ 2*Mnorm*‖off ℓ‖) atTop (𝓝 0) := by
      simpa only [norm_zero,mul_zero] using hOff.norm.const_mul (2*Mnorm)
    exact (hLim.eventually_lt_const hRad).mono (fun _ h ↦ h.le)
  obtain ⟨Lextra,hExtra⟩ := eventually_atTop.1 (hQuad.and (hOffSize.and hPhase))
  obtain ⟨Lreverse,hReverseAt⟩ := eventually_atTop.1 (hPair.and (hLocal.and hDefect))
  let L0 := max (max Lbase Lg) (max Lmid (max Li (max Lextra (trim+2))))
  let L := max L0 Lreverse
  have hL0 : L0 ≤ L := le_max_left _ _
  have hLrev : Lreverse ≤ L := le_max_right _ _
  have hLb : Lbase ≤ L := ((le_max_left _ _).trans (le_max_left _ _)).trans hL0
  have hLg : Lg ≤ L := ((le_max_right _ _).trans (le_max_left _ _)).trans hL0
  have hLm : Lmid ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL0
  have hLi : Li ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hL0
  have hLe : Lextra ≤ L := ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL0
  have hLt : trim+2 ≤ L := ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hL0
  let rb (p : Ioi L) : Ioi Lbase := ⟨p.val,hLb.trans_lt p.property⟩
  let rg (p : Ioi L) : Ioi Lg := ⟨p.val,hLg.trans_lt p.property⟩
  have hrg : Continuous rg := continuous_subtype_val.subtype_mk _
  let g' (p : Ioi L) := g (rb p)
  have hg (p₀ : Ioi L) : ContinuousAt (fun p ↦ (g' p).map) p₀ := by
    let Q := (Gauge (rg p₀)).pullbackParameters rg hrg p₀
    let rval (p : Q.neighborhood) := rb p.val
    have hCorrect (p : Q.neighborhood) := hG (rval p)
    have hQL (p : Q.neighborhood) := hExtra p.val.val (hLe.trans p.val.property.le)
    have hPack (p : Q.neighborhood) := (hCorrect p).1
    have hCpt := hCompact (fun p : Q.neighborhood ↦ p.val.val)
      (continuous_subtype_val.comp continuous_subtype_val) (fun p ↦ hLm.trans p.val.property.le)
    have hCont := continuousAt_cylindrical_retained_exactPacket_map C₀ C₁ ψ eL eR B
      (fun p : Ioi L ↦ p.val) continuous_subtype_val hδ Q N hChart hρ hρN
      (fun _ hz ↦ (hRad₀ hz).1) (fun _ hz ↦ (hRad₁ hz).1)
      K trim hK hKF hKM (fun p ↦ hLt.trans p.val.property.le)
      u.smooth v.smooth (fam u).profile.rate_pos (fam v).profile.rate_pos
      (fam u).profile.readout (fam v).profile.readout (fam u).profile.matrix (fam v).profile.matrix
      KL KR (hExtra p₀.val (hLe.trans p₀.property.le)).2.2
      (fun p ↦ m p.val.val) (fun p ↦ off p.val.val) (fun p ↦ coeff p.val.val)
      (fun p ↦ Tube (rval p)) (fun p ↦ Eq (rval p)) (fun p ↦ Der (rval p))
      (fun p ↦ Sq (rval p)) (fun p ↦ x (rval p)) hPack
      hM.le hC hV.le hd hdR hdSmall hdV (fun p ↦ hVal _ (Tube (rval p)))
      (fun p ↦ ((hQL p).1 (Tube (rval p)) _ _ _ _ _ (hPack p)).2.1)
      (fun p ↦ (hCorrect p).2.2.2.2.2.2.2.1)
      (fun p ↦ (hCorrect p).2.2.2.2.2.2.2.2.1)
      (fun p ↦ (hCorrect p).2.2.2.2.2.2.2.2.2.1)
      (fun p ↦ ⟨(hCorrect p).2.2.1,(hCorrect p).2.2.2.2.1,(hCorrect p).2.2.2.2.2.1,
        (hCorrect p).2.2.2.2.2.2.1.trans (hQL p).2.1⟩) hCpt
    have hCont' : ContinuousAt (fun p : Q.neighborhood ↦ (g' p.val).map) ⟨p₀,Q.base_mem⟩ :=
      hCont.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ (hCorrect p).2.1)
    exact ((continuousWithinAt_iff_continuousAt_domRestrict (fun p : Ioi L ↦ (g' p).map)
      Q.base_mem).2 hCont').continuousAt (Q.isOpen_neighborhood.mem_nhds Q.base_mem)
  have hCont : Continuous (fun p ↦ (g' p).map) := continuous_iff_continuousAt.2 hg
  have hGeom (p : Ioi L) := (hG (rb p)).2.2.2.2.2.2.2.2.2.2.2.1
  have hIndex (p : Ioi L) : levelIndex D j₀ j₁ hRange₀ hRange₁ selection (g' p) = 2 :=
    (hGeom p).2.2.1
  have hNon (p : Ioi L) : (g' p).Nonstationary :=
    (hGeom p).2.2.2
  have hwg (p : Ioi L) : w p.val = g' p := by
    change (if h : Lbase < p.val then g ⟨p.val,h⟩ else g ℓbase) = g (rb p)
    exact dite_eq_left (hLb.trans_lt p.property)
  have hSame : ∀ p q : Ioi L, ∀ a : ℝ,
      (∀ s t, (g' p).map (stripParameter s,t) = (g' q).map (stripParameter (s+a),t)) →
      (p : ℝ) = (q : ℝ) ∧ a = 0 := by
    intro p q a h
    exact hInject p.val (hLi.trans p.property.le) q.val (hLi.trans q.property.le) a
      (by simpa only [hwg p,hwg q] using h)
  have hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ (j₀ : N₀ → Xₘ D) := hLag₀
  have hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ (j₁ : N₁ → Xₘ D) := hLag₁
  obtain ⟨hOpen,e,hE⟩ := selected_indexTwo_actualForwardCollarOpenEmbedding D j₀ j₁ hRange₀ hRange₁
    selection hZero hηr hL₀ hL₁ hReg L g' hCont hNon hIndex hSame
  have hEnergy (p : Ioi L) : (g' p).energy = u.energy+v.energy :=
    (hGeom p).2.1
  have hCentreL (z : Point) (_hz : z ∈ Floer.closedStrip) : S.tube (z,0) = stripMap u.map z := by
    rw [← S.compactTube_pullback,← S.map_zero,hC₀.centre]; rfl
  have hCentreR (z : Point) (_hz : z ∈ Floer.closedStrip) : T.tube (z,0) = stripMap v.map z := by
    rw [← T.compactTube_pullback,← T.map_zero,hC₁.centre]; rfl
  have hRef := eventually_directSplice_middleCentre_nativeClose (u := u) (v := v) ψ S T eL eR
    hZero hx hZeroψ hCentreL hCentreR
  let pL := output.val stripTransportMidpoint
  let pR := input.val stripTransportMidpoint
  have hδr : δ < r := hReg.2.1.trans_le hηr
  have hrRead : 0 < r := hReg.1.trans hδr
  have hmRead : ∀ t, middle.val t ∈ ψ.source := by
    intro t
    rw [Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t]
    exact hx
  have huRead : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map) pL true r := by
    simpa only [pL, Bool.false_eq_true, ↓reduceIte] using
      (NativeCylindricalRigid.selected_endReadoutJets D j₀ j₁ hRange₀ hRange₁ selection u true)
  have hvRead : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap v.map) pR false r := by
    simpa only [pR, Bool.false_eq_true, ↓reduceIte] using
      (NativeCylindricalRigid.selected_endReadoutJets D j₀ j₁ hRange₀ hRange₁ selection v false)
  have hReader : ∀ radRead > (0:ℝ), radRead < ρ → ∃ ε > (0:ℝ), ∀ᶠ ℓ in atTop,
      ∀ (U : SpatialStripTube (Iₘ D) (M := Xₘ D) δ (P ℓ)), U.radius = ρ →
        U.tube = DirectSplice.tube ψ C₀.S C₁.S eL eR ℓ → ∀ w' : Strip A input output,
        (∀ s ≤ -1, ∀ t : ChordInterval, dist (w'.slice s t) (u.slice (s+ℓ) t) < ε) →
        (∀ s ≥ 1, ∀ t : ChordInterval, dist (w'.slice s t) (v.slice (s-ℓ) t) < ε) →
        (∀ s : ℝ, |s| ≤ 2 → ∀ t : ChordInterval,
          dist (w'.slice s t) (middle.val t) < ε ∧
          dist (DirectSplice.tube ψ C₀.S C₁.S eL eR ℓ ((s,t.val),0)) (middle.val t) < ε) →
        ∃ x : Dom ℓ, x ∈ U.region ∧ U.map x = w'.map ∧
          ∀ z ∈ Floer.closedStrip, ‖U.fullBoundedValue x z‖ ≤ radRead := by
    intro radRead hRadRead hRadReadρ
    obtain ⟨ε,hε,hRegional⟩ := exists_selected_reverseReadback_regionalState
      (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
      (lower_mem_range D j₀ hRange₀ v) (upper_mem_range D j₁ hRange₁ v)
      C₀ C₁ ψ eL eR B u.smooth v.smooth N hU₀ hU₁ hF₀ hF₁
      hRead₀ hRead₁ hSource₀ hSource₁ hChart hFlat hρ hRadRead hRadReadρ hρN hrRead hδr
      (fun _ hz ↦ (hRad₀ hz).2) (fun _ hz ↦ (hRad₁ hz).2) middle.val hmRead pL pR huRead hvRead
    refine ⟨ε,hε,?_⟩
    filter_upwards [hRegional] with ℓ hAt U hUρ hUTube w' hL hR hMid
    refine hAt U hUρ hUTube w'.map w'.smooth ?_ ?_ ?_ ?_ ?_ ?_
    · intro side s
      cases side
      · change stripMap w'.map (s,0) ∈ range j₀
        rw [hRange₀]
        change w'.map (stripParameter s,chordParameter 0) ∈ L₀
        rw [show chordParameter (0:ℝ) = chordStart from projIcc_of_mem zero_le_one ⟨le_rfl,zero_le_one⟩]
        exact w'.atLower (stripParameter s)
      · change stripMap w'.map (s,1) ∈ range j₁
        rw [hRange₁]
        change w'.map (stripParameter s,chordParameter 1) ∈ L₁
        rw [show chordParameter (1:ℝ) = chordFinish from projIcc_of_mem zero_le_one ⟨zero_le_one,le_rfl⟩]
        exact w'.atUpper (stripParameter s)
    · simpa only [pL, Bool.false_eq_true, ↓reduceIte] using
        (NativeCylindricalRigid.selected_endReadoutJets D j₀ j₁ hRange₀ hRange₁ selection w' true)
    · simpa only [pR, Bool.false_eq_true, ↓reduceIte] using
        (NativeCylindricalRigid.selected_endReadoutJets D j₀ j₁ hRange₀ hRange₁ selection w' false)
    · intro z hz
      let t : ChordInterval := ⟨z.2,hz.1⟩
      have ht : chordParameter z.2 = t := projIcc_of_mem zero_le_one t.property
      have hs : z.1 < -1 := hz.2
      simpa only [stripMap,Prod.fst_add,Prod.snd_add,add_zero,ht,Strip.slice_apply] using hL z.1 hs.le t
    · intro z hz
      let t : ChordInterval := ⟨z.2,hz.1⟩
      have ht : chordParameter z.2 = t := projIcc_of_mem zero_le_one t.property
      have hs : (1:ℝ) < z.1 := hz.2
      simpa only [stripMap,Prod.fst_sub,Prod.snd_sub,sub_zero,ht,Strip.slice_apply] using hR z.1 hs.le t
    · intro z hz
      let t : ChordInterval := ⟨z.2,hz.1⟩
      have ht : chordParameter z.2 = t := projIcc_of_mem zero_le_one t.property
      have hs : |z.1| < 2 := hz.2
      simpa only [stripMap,ht,Strip.slice_apply] using hMid z.1 hs.le t

  have hRecover (q : ℕ → Floer.StripModuli input output)
      (hq : CylindricalNativeBrokenLimit q u v) :
      ∃ (σ : ℕ → ℕ) (ell : ℕ → Ioi L), Tendsto σ atTop atTop ∧
        Tendsto (fun n ↦ (ell n).val) atTop atTop ∧
        ∀ᶠ n in atTop, (e (ell n)).val = q (σ n) := by
    obtain ⟨wq,hrep,hBroken⟩ := hq
    let l₀ : Ioi L := ⟨L+1,show L < L + 1 from lt_add_of_pos_right L one_pos⟩
    have hIndexEventually := eventually_indexTwo_of_prescribed_cylindricalBrokenLimit
      D j₀ j₁ hRange₀ hRange₁ selection hEI (fun n ↦ (wq n).val) u v
      (g' l₀) (hEnergy l₀) (hIndex l₀) hBroken
    obtain ⟨n₀,hN₀⟩ := eventually_atTop.1 hIndexEventually
    let tail (n : ℕ) := n+n₀
    have hTail : Tendsto tail atTop atTop := by
      refine tendsto_atTop.2 (fun n ↦ (eventually_ge_atTop n).mono (fun m hm ↦ ?_))
      dsimp [tail]
      omega
    let ws (n : ℕ) := (wq (tail n)).val
    have hTwo (n : ℕ) : levelIndex D j₀ j₁ hRange₀ hRange₁ selection (ws n) = 2 := by
      exact hN₀ (tail n) (by dsimp [tail]; omega)
    have hWS : StripBrokenConverges A ws u v := by
      obtain ⟨a,b,hB,hWin,hEnergy⟩ := hBroken
      refine ⟨a ∘ tail,b ∘ tail,hB.comp hTail,?_,hEnergy.comp hTail⟩
      intro K' hK' hKs'
      obtain ⟨hh₀,hh₁⟩ := hWin K' hK' hKs'
      exact ⟨Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ hTail.eventually
        (Metric.tendstoUniformlyOn_iff.1 hh₀ ε hε)),
        Metric.tendstoUniformlyOn_iff.2 (fun ε hε ↦ hTail.eventually
          (Metric.tendstoUniformlyOn_iff.1 hh₁ ε hε))⟩
    obtain ⟨Cex,hCex⟩ := exists_exhaustive_profiles_index_two D j₀ j₁ hRange₀ hRange₁ selection hEI hMass hReg
      hWindowCompact hWindow hZero hL₀ hL₁ hClosed₀ hClosed₁ hFinite hTrans hDistinct ws hTwo
    have hDisc : IsDiscrete (L₀ ∩ L₁) := (finite_inter_of_finite_chords hZero hFinite).isDiscrete
    have hEnergyLe (n : ℕ) : (ws n).energy ≤ (ws 0).energy :=
      (NativeCylindricalRigid.energy_eq_first_of_constant_index D j₀ j₁ hRange₀ hRange₁ selection
        hEI ws hTwo n).le
    obtain ⟨τ,a,b,hτ,hClose⟩ := exists_prescribed_brokenPhysicalSup_of_exhaustiveProfiles D
      j₀ j₁ hRange₀ hRange₁
      (cobordismFixedBoundary_fullAmbientInclusion_isometry D)
      (cobordismFixedBoundary_fullAmbientInclusion D).isImmersion hL₀ hL₁
      hClosed₀ hClosed₁ hZero hDisc hWindowCompact ws (fun n ↦ hWindow (ws n)) hEnergyLe
      Cex hCex u v huN hvN hWS
    have hAt (ℓ : Ioi L) := hReverseAt ℓ.val (hLrev.trans ℓ.property.le)
    have hU (ℓ : Ioi L) := (hG (rb ℓ)).1
    have hNative (ℓ : Ioi L) := (hAt ℓ).1 (Tube (rb ℓ)) (m ℓ.val) (off ℓ.val)
      (Eq (rb ℓ)) (Der (rb ℓ)) (coeff ℓ.val) (hU ℓ)
    have hSmooth (ℓ : Ioi L) (y : Dom ℓ.val) (z : Strip A input output)
        (hy : y ∈ (Tube (rb ℓ)).region) (hyz : (Tube (rb ℓ)).map y = z.map) :
        ContDiffOn ℝ ∞ ((Tube (rb ℓ)).fullBoundedValue y : Point → Fibre) Floer.closedStrip := by
      intro p hp
      refine (hAt ℓ).2.1 (Tube (rb ℓ)) y hy (hU ℓ).1 (hU ℓ).2.1 p hp ?_
      rw [hyz]
      exact z.smooth p hp
    obtain ⟨ell,c,hLong,hMap⟩ := exists_reverse_adopts_exact_selectedTape u v C₀ C₁ ψ eL eR B
      KL KR hKL hKR hδ hρ hM.le hKval L m off coeff
      (fun p ↦ Tube (rb p)) (fun p ↦ Eq (rb p)) (fun p ↦ Der (rb p))
      (fun p ↦ Sq (rb p)) (fun p ↦ x (rb p)) g' hU
      (fun p ↦ (hG (rb p)).2.1)
      (fun p ↦ (hG (rb p)).2.2.2.2.2.2.2.1)
      (fun p ↦ (hG (rb p)).2.2.2.2.2.2.2.2.1)
      (fun p ↦ (hG (rb p)).2.2.2.2.2.2.2.2.2.1)
      (fun p ↦ (hG (rb p)).2.2.2.2.2.2.2.2.2.2.1)
      (fun p ↦ (hAt p).2.2)
      (fun p ↦ (hG (rb p)).2.2.2.2.2.2.2.2.2.2.2.2)
      hNative hSmooth hRef hReader (ws ∘ τ) a b hClose
    refine ⟨tail ∘ τ,ell,hTail.comp hτ.tendsto_atTop,hLong,?_⟩
    filter_upwards [hMap] with n hn
    rw [hE]
    change JainFirst.NativeInterface.V2.stripPoint A input output ⟨g' (ell n),hNon (ell n)⟩ =
      q (tail (τ n))
    rw [← hrep (tail (τ n))]
    apply Quotient.sound
    refine ⟨c n,fun s t ↦ ?_⟩
    change (g' (ell n)).map (stripParameter s,t) =
      (wq (tail (τ n))).val.map (stripParameter (s+c n),t)
    change ((wq (tail (τ n))).val.longitudinalShift (c n)).map = (g' (ell n)).map at hn
    rw [← hn,Strip.longitudinalShift_map,compactStripShift_finite]
  have hForward (ell : ℕ → Ioi L) (hLong : Tendsto (fun n ↦ (ell n).val) atTop atTop) :
      StripBrokenConverges A (fun n ↦ g' (ell n)) u v := by
    refine stripBrokenConverges_cylindrical_of_forwardPhysical g' u v ell hLong ?_ hEnergy
    intro ε hε
    filter_upwards [hLong.eventually (hTailPhysical ε hε)] with n hn
    simpa only [hwg (ell n)] using And.intro hn.1 hn.2.1
  refine ⟨L,g',hNon,hCont,?_,_,e,hOpen.isOpen_range,hE,?_,?_⟩
  · intro p
    exact ⟨hIndex p,(hGeom p).1,hEnergy p⟩
  · exact isOpenEmbedding_cylindricalOnePair_closedCollar e hOpen.isOpen_range
  · intro q
    exact tendsto_cylindrical_originalCollar_iff_nativeBroken e hOpen.isOpen_range u v
      (cylindrical_nativeBrokenLimit_of_longTails e u v g' hNon hE hForward)
      (cylindrical_longTails_of_nativeBroken_subsequenceRecovery e u v hRecover) q

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_original_cylindrical_indexTwo_closedCollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_selected_original_cylindrical_indexTwo_closedCollar
