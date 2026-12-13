module
import all JainFirst.Pairwise.UpperHamiltonianStrips
public import JainFirst.Unconditional.CompactChainMaps.Norm
public import JainFirst.Pairwise.UpperHamiltonianStrips
public import JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
public import JainFirst.Pairwise.UpperHamiltonianMap
public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Generic

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactTailRealization
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.TailSliceWidth
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DensityNonnegative
public import JainFirst.GraphNativeStripConcentration
public import JainFirst.Floer.V4.PairExistence.SpatialSphereNormalization
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.HamiltonianImageStripData
import all TauCeti.Geometry.Manifold.Flow.TimeDependent
import all JainFirst.StripCompactnessRescaling

/-! Regularity of every original solution passes to the upper Hamiltonian image. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology NNReal

namespace JainFirst.Unconditional.CompactChainMaps

open Floer Floer.V4

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4096

variable {E : Type} [Fintype E]

local notation "Dt" => Dart E
local notation "X" => (Dt → UnitSphere)
local notation "Y" => (Dt → Vec3)
local notation "IX" => sphereProductModel Dt
local notation "Ω" => sphereProductForm Dt
local notation "hΩ" => sphereProductForm_isSymplectic Dt
local notation "ι" => sphereProductInclusion Dt
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)
local notation "T" => (Dt → EuclideanSpace ℝ (Fin 2))


open NativeInterface.V2 Native.StripAnalysis Floer.V4.UpperTransport
  CylindricalEndData.ImageEnd.Transport
local notation "nd" => (hΩ).isNondegenerate

theorem upper_regular (A P : StripData Ω) (low high : BraneData IX X)
    (hb : ∀ y, MDifferentiableAt high.model IX high.embedding y)
    {L₀ L₁ : Set X} (hl : low.support = L₀) (hh : high.support = L₁)
    {δ : ℝ} (hreg : ∀ {i o : HamiltonianChord P L₀ L₁} (v : Strip P i o),
      ActualStripStateRegular low high δ v)
    {i o : HamiltonianChord (upperFrameData A P hΩ) L₀ (chordFlow A 0 1 '' L₁)}
    (u : Strip (upperFrameData A P hΩ) i o) :
    ActualStripStateRegular low (movedBrane high (chordFlow A 0 1)) δ u := by
  obtain ⟨i,rfl⟩ := (upperChordEquiv A P hΩ (L₀ := L₀) (L₁ := L₁)).surjective i
  obtain ⟨o,rfl⟩ := (upperChordEquiv A P hΩ (L₀ := L₀) (L₁ := L₁)).surjective o
  obtain ⟨v,rfl⟩ := (upperStripHomeomorph A hΩ (input := i) (output := o)).surjective u
  obtain ⟨K,hK,hn⟩ := push_control A
  have hψ : ContMDiff (𝓘(ℝ).prod IX) IX ∞ (uncurry fun t : ℝ ↦ chordFlow A 0 t) :=
    (chordFlow_contMDiff A nd).comp
      (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hlo (z : X) (w : TangentSpace IX z) : low.TangentAt z w ↔
      low.TangentAt (chordFlow A 0 0 z) (pushTangent A nd 0 z w) := by
    refine braneData_tangentAt_congr low (chordFlow_self A 0 z).symm ?_
    have h : chordFlow A 0 0 = id := funext (chordFlow_self A 0)
    rw [pushTangent_apply,h,mfderiv_id]
    rfl
  have hup (z : X) (w : TangentSpace IX z) : high.TangentAt z w ↔
      (movedBrane high (chordFlow A 0 1)).TangentAt (chordFlow A 0 1 z)
        (pushTangent A nd 1 z w) :=
    (movedBrane_tangentAt_iff high hb (chordFlow A 0 1)
      (chordFlow_injective A nd 0 1) (mdifferentiableAt_chordFlow A nd 0 1)
      (injective_mfderiv_chordFlow_toOne A nd 0) rfl (pushTangent_apply A nd 1 z w).symm).symm
  have hhigh : (movedBrane high (chordFlow A 0 1)).support = chordFlow A 0 1 '' L₁ := by
    rw [← hh]
    exact range_comp (chordFlow A 0 1) high.embedding
  exact actualStripStateRegular_of_transport (fun t ↦ chordFlow A 0 t)
    (pushTangent A nd) (forward A nd)
    low (movedBrane high (chordFlow A 0 1)) low high hψ
    (fun t ↦ chordFlow_injective A nd 0 t) (pushTangent_apply A nd)
    (fun m _ hw ↦ stripMap_forward A nd m hw)
    (fun m hm _ hw ↦ residual_forward A P hΩ m hm hw)
    hlo hup hK hn hl hhigh _ v rfl (hreg v)


end JainFirst.Unconditional.CompactChainMaps
