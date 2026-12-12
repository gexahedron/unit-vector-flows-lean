module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameArea
public import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
public import JainFirst.Native.SliceBlockGeometry
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame
import all JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
import all JainFirst.Floer.V4.PairExistence.RoundReference

/-! In the based gauge the end transport starts at the actual lower frame. It follows the original Hamiltonian flow across the whole chord. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)

variable (u : C(ChordInterval × ChordInterval, D → UnitSphere)) (T : StripProductTransport u)

local notation "origin" => u (stripTransportMidpoint, stripTransportMidpoint)

def round : AlmostComplexStructure Fibre :=
  ((potentialProductStructure D).almostComplexStructureAt origin).transport
    (tangentSpaceCastModel Iₛ origin).toLinearEquiv

theorem round_compatible : (modelSymplecticForm u).Compatible (round u) :=
  ((Native.Slice.Block.productStructure_compatible D).compatibleAt origin).transport
    (tangentSpaceCastModel Iₛ origin).toLinearEquiv

theorem round_matrix : (round u).toLinearMap.toContinuousLinearMap = modelStructure (u := u) := by
  apply ContinuousLinearMap.ext
  intro v
  change round u v = modelStructure (u := u) v
  rw [round, AlmostComplexStructure.transport_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  rfl

variable {P : StripData (sphereProductForm D)} {L₀ L₁ : Set (D → UnitSphere)}
    (γ : HamiltonianChord P L₀ L₁) (a : ChordInterval)
    {δ : ℝ} {Q₀ Q₁ : Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
    {Jp Zp : ℝ → (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → EuclideanSpace ℝ (Fin 2))}
    (B : NormalizedEndAttachment δ Q₀ Q₁ Jp Zp)
    (e : (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] TangentSpace (sphereProductModel D) (γ.val chordStart))

theorem based_actual_flow
    (hG : ∀ t ∈ Width, ∀ v : Fibre,
      (T.tangentFromModel (a,chordParameter t) (B.gauge t v) : Fibre) =
        chordFlowTangentTransport P (hωD).isNondegenerate (γ.val chordStart) t (e v))
    (t : ℝ) (ht : t ∈ Width) (v : Fibre) :
    (T.tangentFromModel (a,chordParameter t) (based B t v) : Fibre) =
      mfderiv Iₛ Iₛ (chordFlow P 0 t) (γ.val chordStart)
        (show Fibre from T.tangentFromModel (a,chordStart) v) := by
  let w := (B.gauge 0).symm v
  have he : (chordFlow P 0 0 : Target → Target) = id := funext (chordFlow_self P 0)
  have hc : chordParameter (0 : ℝ) = chordStart := projIcc_of_mem zero_le_one chordStart.property
  have h0 : (T.tangentFromModel (a,chordStart) v : Fibre) = e w := by
    have H := hG 0 (left_mem_Icc.mpr zero_le_one) w
    have hv : B.gauge 0 w = v := (B.gauge 0).apply_symm_apply v
    rw [hv,hc,chordFlowTangentTransport_apply] at H
    change (T.tangentFromModel (a,chordStart) v : Fibre) =
      mfderiv Iₛ Iₛ (chordFlow P 0 0) (γ.val chordStart) (e w) at H
    rw [he,mfderiv_id] at H
    exact H
  have H := hG t ht w
  rw [chordFlowTangentTransport_apply] at H
  rw [h0]
  exact H

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
