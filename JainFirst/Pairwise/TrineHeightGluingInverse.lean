module

public import JainFirst.Pairwise.TrineHeightGluingInverseCoefficients
public import JainFirst.Pairwise.TrineHeightGluingInverseOperators
public import JainFirst.Pairwise.TrineSpatialGluingPatchActual
public import JainFirst.Pairwise.TrineSpatialGluingCommutatorActual
public import JainFirst.Pairwise.TrineSpatialGluingCommutatorModels
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceFixedInverse

/-!
# Uniform inverses for the actual whole spatial splice equation

The original component symbols, the complete stationary weight
transition, the actual moving-frame bounds, and the physical finite
coefficient readbacks supply the native fixed-weight splice inverse.
Its coefficient is the derivative of the same whole nonlinear equation.
One bound applies to every admissible physical tube packet at every
sufficiently large neck length, without changing the original weight.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "PairFeatures" => TrineSpatialFeatures × TrineSpatialFeatures × ℝ
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp (Fibre × Fibre × Fibre →L[ℝ] Fibre) ∞ ν
local notation "Y" => StripLp (E := Fibre) 4
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)

/-- A fixed actual nonlinear splice family together with its uniformly
bounded native derivative inverses. All original representatives,
component charts, coefficients, and the regularity weight are retained. -/
structure TrineHeightGluingInverseFamily where
  left_alignment : Fibre ≃L[ℝ] Fibre
  right_alignment : Fibre ≃L[ℝ] Fibre
  aligned : TrineGluingAlignedMiddle D L.representative R.representative L.transport R.transport ψ left_alignment right_alignment
  middle_data : TrineGluingMiddleCoefficientData L.representative R.representative L.transport R.transport ψ left_alignment right_alignment
  whole_data : TrineGluingWholeCoefficientData L.component R.component ψ
    left_alignment right_alignment middle_data
  radius : ℝ
  neighbourhood : Set PairFeatures
  chart_radius : ℝ
  radius_pos : 0 < radius
  radius_cap : radius ≤ whole_data.radius
  neighbourhood_open : IsOpen neighbourhood
  chart_radius_pos : 0 < chart_radius
  chart_target : closedBall (0 : Fibre) chart_radius ⊆ ψ.target
  round_structure : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : Fibre) chart_radius,
    ∀ w : Fibre, chordFlowPulledStructure D hσ (ψ.symm y) t w =
      triangleProductStructure.toEndomorphism (ψ.symm y) w
  splice_smooth : ContDiffOn ℝ ∞ (compactChordSplice
    (trineGluingChordReadout L.representative.map D ψ) (trineGluingChordReadout R.representative.map D ψ)
    left_alignment right_alignment) (neighbourhood ×ˢ ball 0 radius)
  stationary_mem : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
    (trineSpatialFeatures L.representative.map L.transport (chordFinish,t),
      trineSpatialFeatures R.representative.map R.transport (chordStart,t),β) ∈ neighbourhood
  finite_regular : ∀ q ∈ neighbourhood, ∀ x ∈ ball (0 : Fibre) radius,
    compactChordSplice (trineGluingChordReadout L.representative.map D ψ)
      (trineGluingChordReadout R.representative.map D ψ) left_alignment right_alignment (q,x) ∈
        ball 0 chart_radius ∧
    (fiberDerivative (compactChordSplice (trineGluingChordReadout L.representative.map D ψ)
      (trineGluingChordReadout R.representative.map D ψ) left_alignment right_alignment) (q,x)).IsInvertible
  inverse_bound : ℝ
  inverse_bound_pos : 0 < inverse_bound
  eventual_inverse : ∀ᶠ ℓ : ℝ in atTop,
    Nonempty (TrineGluingNonlinearTubeData L.component R.component ψ B left_alignment
      right_alignment middle_data whole_data radius neighbourhood chart_radius ℓ) ∧
    ∀ C : TrineGluingNonlinearTubeData L.component R.component ψ B left_alignment
        right_alignment middle_data whole_data radius neighbourhood chart_radius ℓ,
      ∃ Q : Y →L[ℝ] StripW1p δ
          (chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
            left_alignment right_alignment B ℓ) 4,
        (C.tube.spatialLinearization
          (trineSpatialGluingWholeBackground L.representative R.representative L.transport R.transport L.component.background R.component.background ℓ)
          whole_data.domain whole_data.domain_isOpen
          (trineSpatialGluingWholePrincipal L.representative.map R.representative.map D ψ left_alignment right_alignment)
          (trineSpatialGluingWholeResidual L.representative.map R.representative.map D ψ left_alignment right_alignment)
          C.principal_smooth C.residual_smooth).comp Q = ContinuousLinearMap.id ℝ Y ∧
        ‖Q‖ ≤ inverse_bound

/-- The actual geometric and nonlinear producers discharge every norm,
trace, and commutator input of the fixed-weight splice inverse. The local
inverse family is the concrete three-model datum produced above. -/
theorem exists_trineHeight_actual_gluingInverseFamily
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (hδ : 0 ≤ δ)
    (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    (hFrame : partialChartFrame ψ (middle.val chordStart) hx =
      tangentSpaceCastModel I₃ (middle.val chordStart))
    (hLower : ψ.toOpenPartialHomeomorph.IsImage globalTrine (B false))
    (hUpper : ψ.toOpenPartialHomeomorph.IsImage (chordFlow D 0 1 ⁻¹' globalEquators) (B true))
    (Q₀ : ∀ i : Fin 3, Y →L[ℝ] StripW1p 0 (trineHeightGluingLocalPlanes L R B i) 4)
    (hQ₀ : ∀ i : Fin 3,
      (stripJetOperator 0 (trineHeightGluingLocalPlanes L R B i) 4
        (trineHeightGluingLocalCoefficients L R ψ i)).comp (Q₀ i) = ContinuousLinearMap.id ℝ Y) :
    Nonempty (TrineHeightGluingInverseFamily L R ψ B) := by
  classical
  obtain ⟨eL,eR,hMiddle,N,A,r,W,rChart,hr,hCap,hW,hrChart,hChart,hRoundChart,
      hΦ,hEnd,hFinite,hTubes⟩ :=
    exists_trineHeight_nonlinearSpliceTubes L.component R.component ψ B ε hε hπ
      hH hRound L.certified R.certified hδ hx hzero hFrame hLower hUpper
  let Packet (ℓ : ℝ) := TrineGluingNonlinearTubeData
    L.component R.component ψ B eL eR N A r W rChart ℓ
  change ∀ᶠ ℓ : ℝ in atTop, Nonempty (Packet ℓ) at hTubes
  let Φ := compactChordSplice
    (trineGluingChordReadout L.representative.map D ψ) (trineGluingChordReadout R.representative.map D ψ) eL eR
  let 𝒥 := triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph
  let J := chordSplicedFibreJacobian D hσ ψ L.component.tube R.component.tube eL eR
  let q := spatialSpliceMiddleFeature
    (trineSpatialResidualFeatureMap L.representative.map L.transport) (trineSpatialResidualFeatureMap R.representative.map R.transport)
  let coeff : ℝ → Symbol := fun ℓ ↦ if h : Nonempty (Packet ℓ) then
    (Classical.choice h).coefficient else constantStripJetSymbol (0 : Fibre →L[ℝ] Fibre)
  have hCoeff (ℓ : ℝ) (h : Nonempty (Packet ℓ)) :
      coeff ℓ = (Classical.choice h).coefficient := by simp only [coeff, dite_eq_left h]
  have hA (ℓ : ℝ) : ∀ᵐ z ∂ν, ∀ x : Fibre, coeff ℓ z (0,x,0) = x := by
    by_cases h : Nonempty (Packet ℓ)
    · rw [hCoeff ℓ h]
      exact (Classical.choice h).coefficient_ds
    · simp only [coeff, dite_eq_right h]
      filter_upwards [constantStripJetSymbol_ae (0 : Fibre →L[ℝ] Fibre)] with z hz x
      simpa only [map_zero, add_zero] using hz (0,x,0)
  obtain ⟨M₀,M₁,M₂,M₃,hM₀,hM₁,hM₂,hM₃,hFrames⟩ :=
    exists_trineSpatial_uniform_gluingFrame_bounds D L.representative R.representative L.transport R.transport L.component.tube R.component.tube
      ψ eL eR L.component.background R.component.background
      L.component.background_jet R.component.background_jet hr hW hΦ hEnd
      (fun a ha ↦ (hFinite a ha 0 (mem_ball_self hr)).2) (by
        filter_upwards [hTubes] with ℓ hC z hz hs
        simpa only [spatialSpliceMiddleFeature, trineSpatialResidualFeatureMap,
          Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, add_zero, sub_zero] using
          ((Classical.choice hC).frame_literal z hz hs).1)
  have hTrace := hTubes.mono fun ℓ hC ↦ (Classical.choice hC).middle_planes
  have hExterior : ∀ᶠ ℓ : ℝ in atTop,
      (∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 0 → ∀ j : Fibre × Fibre × Fibre,
        coeff ℓ z (eL.symm j.1,eL.symm j.2.1,eL.symm j.2.2) =
          eL.symm (L.coefficient (z+(ℓ,0)) j)) ∧
      (∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 2 → ∀ j : Fibre × Fibre × Fibre,
        coeff ℓ z (eR.symm j.1,eR.symm j.2.1,eR.symm j.2.2) =
          eR.symm (R.coefficient (z+(-ℓ,0)) j)) := by
    filter_upwards [hTubes, eventually_ge_atTop (16 : ℝ)] with ℓ hC hLong
    rw [hCoeff ℓ hC]
    exact (Classical.choice hC).raw_exterior_conjugacy hLong L.coefficient R.coefficient
      L.coefficient_ae_eq_physical R.coefficient_ae_eq_physical
      L.physicalZeroth_differentiableAt_zero R.physicalZeroth_differentiableAt_zero
  have hMid : ∀ᶠ ℓ : ℝ in atTop, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ 1 →
      ∃ J₀ K₀ : Fibre →L[ℝ] Fibre,
        (∀ j : Fibre × Fibre × Fibre, coeff ℓ z j = j.2.1+J₀ j.2.2+K₀ j.1) ∧
        compactSpliceCentreModel Φ 𝒥 (q ℓ z,fderivWithin ℝ (q ℓ) Floer.closedStrip z) =
          (J₀,K₀,(J ℓ z).inverse,fderiv ℝ (fun w ↦ (J ℓ w).inverse) z) := by
    filter_upwards [hTubes, eventually_ge_atTop (0 : ℝ)] with ℓ hC hLong
    rw [hCoeff ℓ hC]
    exact (Classical.choice hC).middle_symbol_readback hLong hW hΦ hChart hRoundChart
  have hDefect := eventually_trineHeight_middleStationaryDefect_small L.representative R.representative L.transport R.transport ψ eL eR
    ε hε hπ hH hRound L.certified R.certified hx hzero hMiddle
  have hCompare := TrineGluing.eventually_spatialSplice_modelCommutators_of_finiteDefect
    δ hδ eL eR J coeff L.coefficient R.coefficient Φ 𝒥
    (fun ℓ z ↦ (q ℓ z,fderivWithin ℝ (q ℓ) Floer.closedStrip z))
    (hExterior.mono fun _ h ↦ h.1) (hExterior.mono fun _ h ↦ h.2) hMid hDefect
  obtain ⟨K,hK,hInverse⟩ := exists_spatialChordSplice_fixedWeight_rightInverse
    D hσ ψ L.component.tube R.component.tube eL eR B coeff
    (trineHeightGluingLocalCoefficients L R ψ) Q₀ hQ₀ hA hM₀ hM₁ hM₂ hM₃
    hTrace (hFrames.mono fun _ h ↦ ⟨h.1,h.2.1⟩) (hFrames.mono fun _ h ↦ h.2.2) hCompare
  refine ⟨{
    left_alignment := eL
    right_alignment := eR
    aligned := hMiddle
    middle_data := N
    whole_data := A
    radius := r
    neighbourhood := W
    chart_radius := rChart
    radius_pos := hr
    radius_cap := hCap
    neighbourhood_open := hW
    chart_radius_pos := hrChart
    chart_target := hChart
    round_structure := hRoundChart
    splice_smooth := hΦ
    stationary_mem := hEnd
    finite_regular := hFinite
    inverse_bound := K
    inverse_bound_pos := hK
    eventual_inverse := ?_ }⟩
  filter_upwards [hTubes,hInverse] with ℓ hC hInv
  refine ⟨hC,fun C ↦ ?_⟩
  obtain ⟨Q,hQ,hBound⟩ := hInv
  refine ⟨Q,?_,hBound⟩
  rw [C.tube.spatialLinearization_eq_centreJetOperator]
  change (stripJetOperator δ _ 4 C.coefficient).comp Q = _
  rw [C.coefficient_eq (Classical.choice hC), ← hCoeff ℓ hC]
  exact hQ

/-- The original isolated pair supplies its actual whole nonlinear
splice family with uniformly bounded derivative right inverses. The
admissible interval is selected before the datum; the accepted positive
weight is preserved throughout all choices and all neck lengths. -/
theorem exists_trineHeight_family_uniform_isolatedPairInverse
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (input output : HamiltonianChord D globalTrine globalEquators)
        (u : Strip D input output), u.Nonstationary →
          Nonempty (TrineSpatialOffCenterRegularity u δ)) →
      ∀ (input middle output : HamiltonianChord D globalTrine globalEquators)
        (q₀ : IsolatedStrip middle output) (q₁ : IsolatedStrip input middle),
        ∃ (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
          (S₀ : TrineHeightIsolatedPairSplice L R),
          L.directional_radius = δ ∧ R.directional_radius = δ ∧
          Nonempty (TrineHeightGluingInverseFamily L R S₀.chart S₀.planes) := by
  obtain ⟨κ,hκ,hLocal⟩ := exists_trineHeight_family_uniform_isolatedPairLocalModels ε hε hπ
  refine ⟨κ,hκ,fun D hH hRound δ hδ hδκ hReg input middle output q₀ q₁ ↦ ?_⟩
  obtain ⟨L,R,S₀,hL,hR,Q₀,hQ₀⟩ :=
    hLocal D hH hRound δ hδ hδκ hReg input middle output q₀ q₁
  exact ⟨L,R,S₀,hL,hR,exists_trineHeight_actual_gluingInverseFamily L R S₀.chart S₀.planes
    ε hε hπ hH hRound hδ.le S₀.center_mem S₀.centered S₀.normalized S₀.lower S₀.upper Q₀ hQ₀⟩

end JainFirst.Pairwise.TrineAmbient
