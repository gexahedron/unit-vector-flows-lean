module

public import JainFirst.Unconditional.CylindricalRegularity.Stationary.Family
public import JainFirst.Pairwise.NativeCylindricalSpliceMiddleDarbouxInverse
public import JainFirst.Pairwise.CobordismFixedBoundaryEndCoordinates
public import JainFirst.Pairwise.CobordismFixedBoundaryEndWeightTransport
public import JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
import all JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndWeights
import all JainFirst.Native.BlockF2WeightGauge

/-!
Retain the true time-dependent stationary physical operator at the *same*
cap used for stationary regularity. Read its middle-neck right inverse in the
literal Darboux chart using the exact smooth weight gauge, not a directional
weight or an autonomous replacement of the physical complex structure.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block
open JainFirst.Unconditional.CylindricalRegularity.Stationary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000
set_option synthInstance.maxHeartbeats 120000

local notation "Point" => (ℝ × ℝ)
local notation "Jet" V:max => (V × V × V)
local notation "Symbol" V:max => (Jet V →L[ℝ] V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance cylindricalSpliceCapFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section StationaryCap

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}

/-- The stationary G3 cap together with its original timed inverse, before a
weight or a family member has been selected. The symbol family is chosen once
on the finite chord carrier. -/
theorem exists_stationaryRegularCap_with_physicalInverse
    (hω : form.IsSymplectic) (hJ₀ : form.Compatible (A.complexStructure.freezeSmooth 0))
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    {L₀ L₁ : Set M} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    {Λ D : Type} [Finite D] (family : Λ → StripData form)
    (hZero : ∀ k t y, (family k).hamiltonian (t, y) = 0)
    (p : D → N₀) (q : D → N₁) (hx : ∀ d, j₀ (p d) = j₁ (q d))
    (hTrans : ∀ d, IsCompl (LinearMap.range (mfderiv I₀ I j₀ (p d)).toLinearMap)
      (LinearMap.range (mfderiv I₁ I j₁ (q d)).toLinearMap))
    (hCover : ∀ k (g : HamiltonianChord (family k) L₀ L₁), ∃ d : D, j₀ (p d) = g.val chordStart)
    {K : Set (ℝ × M)} (hK : IsClosed K)
    (hEnd : ∀ d t, t ∈ Icc (0 : ℝ) 1 → (t, j₀ (p d)) ∉ K)
    (hFrozen : ∀ k z, z ∉ K →
      (family k).complexStructure.tangentEndomorphism z = A.complexStructure.tangentEndomorphism z) :
    ∃ β > (0 : ℝ), ∃ models : D → Lp (Symbol E) ∞ ν,
      (∀ d k, ∀ᵐ z ∂ν, ∀ v : Jet E,
        models d z v = v.2.1 + familyEndWeightModel (family k) (j₀ (p d)) z.2 v.2.2) ∧
      (∀ δ : ℝ, 0 < δ → δ < β → ∀ (d : D) (_k : Λ),
        (stripJetOperator δ
          (cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I)
            j₀ j₁ (p d) (q d)) 4 (models d)).IsInvertible) ∧
      (∀ δ : ℝ, 0 < δ → δ < β → ∀ k {input output : HamiltonianChord (family k) L₀ L₁}
        (u : Strip (family k) input output), ¬ u.Nonstationary →
        ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
          (cobordismFixedBoundary_embeddingBrane j₁) δ u) := by
  classical
  subst hRange₀ hRange₁
  obtain ⟨_, _, η, hη, -, hFam⟩ := exists_cobordismFixedBoundary_family_uniform_actualWeightedFredholm
    (i := i) hω hJ₀ hL₀ hL₁ family hZero p q hx hTrans hCover hK hEnd hFrozen
  obtain ⟨η', hη', hModel⟩ := exists_cobordismFixedBoundary_family_finite_physicalEndpointWeights
    hω hJ₀ hL₀ hL₁ family p q hx hTrans (fun k d t ht ↦ hFrozen k (t, j₀ (p d)) (hEnd d t ht))
  choose models hModels using hModel
  have hActualInverse (δ : ℝ) (hδ : 0 < δ) (hδβ : δ < min η η') (d : D) (k : Λ) :
      (stripJetOperator δ
        (cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I)
          j₀ j₁ (p d) (q d)) 4 (models d)).IsInvertible := by
    exact ((hModels d k).2 δ (by
      rw [abs_of_pos hδ]
      exact hδβ.trans_le (min_le_right _ _))).1
  refine ⟨min η η', lt_min hη hη', models, (fun d k ↦ (hModels d k).1), ?_, ?_⟩
  · exact hActualInverse
  · intro δ hδ hδβ k input output u hu
    have hconst : ∀ q, u.map q = input.val chordStart := map_eq_of_not_nonstationary (hZero k) u hu
    obtain ⟨d, hd⟩ := hCover k input
    obtain ⟨-, hF⟩ := hFam k u
    obtain ⟨_, _, hC⟩ := hF (constantFrame i u.map (input.val chordStart) hconst)
      (constantFrame_common i u.map (input.val chordStart) hconst)
      (fun b ↦ constantFrame_profile i u.map (input.val chordStart) hconst b
        (fun s ↦ (Real.exp_pos _).le))
    obtain ⟨C, -, hZeroSec, -, hDeriv, -⟩ := hC δ hδ.le (hδβ.trans_le (min_le_left _ _))
    let S := models d
    have hSym := (hModels d k).1
    have hI := hActualInverse δ hδ hδβ d k
    have hSymbol : C.centreSymbol = S := by
      apply Lp.ext
      filter_upwards [centreSymbol_ae_of_constant (hZero k) u hconst C, hSym] with z h1 h2
      refine ContinuousLinearMap.ext fun v ↦ ?_
      rw [h1, h2, hd]
    have hPlanes := tracePlanes_constantFrame i j₀ j₁ u.map (input.val chordStart) hconst
      u.atLower u.atUpper hd ((hx d).symm.trans hd)
    have hOnto : Surjective C.linearization := by
      rw [C.linearization_eq_centreSymbol, hSymbol]
      exact surjective_stripJetOperator_of_planes_eq hPlanes hI
    exact actualStripStateRegular_of_surjective_linearization (hZero k) hi hδ C hZeroSec hDeriv hOnto

end StationaryCap

section DarbouxMiddle

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M}

/-- Apply the inverse retained by the original joint cap at its already
selected weight. The conclusion is on the *supplied* middle splice symbol
and boundary planes (not on a different choice of coefficients or traces).
The only fibre change is the derivative of the actual Darboux chart. -/
theorem exists_cylindricalSpliceMiddleRightInverse (A : StripData form)
    (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hx : x ∈ ψ.source) (hOrigin : ψ x = 0)
    (P : Bool → Submodule ℝ E) (B : Bool → Submodule ℝ V)
    (hTrace : ∀ b, B b = (P b).map (partialChartFrame ψ x hx).toLinearMap)
    (δ : ℝ) (S : Lp (Symbol E) ∞ ν)
    (hS : ∀ᵐ z ∂ν, ∀ v : Jet E, S z v = v.2.1 + familyEndWeightModel A x z.2 v.2.2)
    (hInv : (stripJetOperator δ (fun b _ ↦ P b) 4 S).IsInvertible)
    (middle : Lp (Symbol V) ∞ ν)
    (hMiddle : ∀ᵐ z ∂ν, ∀ v : Jet V, middle z v =
      v.2.1 + cobordismFixedBoundary_endComplex A ψ (z.2, 0) v.2.2 -
        stripWeightLogDerivative δ z.1 • v.1) :
    ∃ Q : StripLp (E := V) 4 →L[ℝ] StripW1p 0 (fun b _ ↦ B b) 4,
      (stripJetOperator 0 (fun b _ ↦ B b) 4 middle).comp Q = ContinuousLinearMap.id ℝ _ := by
  have hPhysical : ∀ᵐ z ∂ν, ∀ v : Jet E,
      S z v = v.2.1 + cobordismFixedBoundary_physicalEndpointComplex A x z.2 v.2.2 := by
    simpa only [familyEndWeightModel,LinearMap.coe_toContinuousLinearMap'] using hS
  exact exists_cylindricalSpliceMiddleRightInverse_physical A x ψ hx hOrigin
    P B hTrace δ S hPhysical hInv middle hMiddle

end DarbouxMiddle

end JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.exists_stationaryRegularCap_with_physicalInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_stationaryRegularCap_with_physicalInverse

/-- info: 'JainFirst.Pairwise.exists_cylindricalSpliceMiddleRightInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.exists_cylindricalSpliceMiddleRightInverse
