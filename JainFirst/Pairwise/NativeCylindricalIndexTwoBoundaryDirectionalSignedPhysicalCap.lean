module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryDirectionalStationary
public import JainFirst.Pairwise.NativeCylindricalSpliceMiddleInverse
public import JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndSplice
public import JainFirst.Native.StripAnalysis.StripDirectionalParametrix
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndReference
import all JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.StripAnalysis.VariablePrincipalFredholm
import all JainFirst.Native.BlockF2TwoTailCover
import all JainFirst.Native.BlockF2WeightGauge
import all JainFirst.Native.BlockF2FibreTransport

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
The actual timed stationary limiting operators give both directional end
models at the original absolute weight. Scalar shifting preserves every
actual fibre commutator and all moving boundary planes.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis Native.Slice.Block

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "Point" => (ℝ × ℝ)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Jet" V:max => (V × V × V)
local notation "Symbol" V:max => (Jet V →L[ℝ] V)
local notation "PlaneField" V:max => (Bool → ℝ → Submodule ℝ V)
local instance directionalSignedCapFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section SignedPhysicalCap

open JainFirst.Unconditional.CylindricalRegularity.Stationary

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

/-- The initial stationary proof keeps both signed weighted timed-end
inverses and both constant-core references. All are the original finite
physical endpoint model witnesses, not chosen after fixing δ. -/
theorem exists_stationaryRegularCap_with_signedPhysicalInverses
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
      (∀ δ : ℝ, |δ| < β → ∀ (d : D) (k : Λ),
        let P := cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I)
          j₀ j₁ (p d) (q d)
        (stripJetOperator δ P 4 (models d)).IsInvertible ∧
        (stripConstantPrincipal (familyEndWeightModel (family k) (j₀ (p d)) 0)
          δ P 4).IsInvertible) ∧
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
  have hActualInverse (δ : ℝ) (hδβ : |δ| < min η η') (d : D) (k : Λ) :
      let P := cobordismFixedBoundary_physicalEndpointPlanes (I₀ := I₀) (I₁ := I₁) (I := I)
        j₀ j₁ (p d) (q d)
      (stripJetOperator δ P 4 (models d)).IsInvertible ∧
      (stripConstantPrincipal (familyEndWeightModel (family k) (j₀ (p d)) 0)
        δ P 4).IsInvertible :=
    (hModels d k).2 δ (hδβ.trans_le (min_le_right _ _))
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
    have hδabs : |δ| < min η η' := by simpa only [abs_of_pos hδ] using hδβ
    have hI := (hActualInverse δ hδabs d k).1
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

end SignedPhysicalCap

end JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds

/-- info: 'JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.exists_stationaryRegularCap_with_signedPhysicalInverses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSpliceDirectionalEnds.exists_stationaryRegularCap_with_signedPhysicalInverses
