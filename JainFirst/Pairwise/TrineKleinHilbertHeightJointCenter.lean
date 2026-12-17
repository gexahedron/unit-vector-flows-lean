module

public import JainFirst.Pairwise.TrineKleinHilbertHeightFamily
public import JainFirst.Pairwise.TrineKleinHilbertJointCenter
public import JainFirst.Pairwise.TrineSpatialFredholmCenter
import all JainFirst.Floer.Strip
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional

/-!
# Actual joint centres for the first-height family

The retained Fredholm tube is used unchanged as the state chart of the
concrete Hilbert family. The frozen cutoff, symmetry and escape hypotheses
of universal surjectivity are all supplied by the constructed family.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 NativeInterface NativeInterface.V2
open JainFirst.Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I₃
local notation "Time" => ℝ × TrineProduct
local notation "Λ" => HilbertParameters
local notation "End" => TrineArcFibre →L[ℝ] TrineArcFibre
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "Jets" => TrineSpatialJetFeatures
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace TrineArcFibre := FiniteDimensional.proper ℝ TrineArcFibre

namespace TrineKleinHilbertHeightFamily

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)

/-- A physical Fredholm centre gives the actual jointly smooth section and
onto universal derivative for every nonstationary strip of this family. -/
theorem jointCenter (hε : 0 < ε) (hπ : ε < Real.pi) (a : Λ)
    {input output : HamiltonianChord (F.data a) globalTrine globalEquators}
    (u : Strip (F.data a) input output) (hu : u.Nonstationary) {δ : ℝ}
    (C : TrineSpatialFredholmCenter u δ) :
    Nonempty (TrineRelativeJointCenter F.data a u δ) := by
  have hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2
        ((0 : ∀ q : Time, EndAt q.2) q)) :=
    (contMDiff_zeroSection ℝ (fun x : TrineProduct ↦ EndAt x)).comp contMDiff_snd
  exact exists_trineKleinHilbert_jointCenter F.data a u hu C.transport C.tube
    C.tube_literal C.tube_center C.background C.features C.features_open C.domain
    ((contDiffOn_trineSpatialResidualPrincipal u.map (F.data a)).mono C.domain)
    ((contDiffOn_trineSpatialResidualZeroth u.map (F.data a)).mono C.domain)
    C.background_mem C.background_jet C.derivative_fredholm
    (fun b ↦ F.hamiltonian_eq b a) F.smooth 0 hSmooth₀
    F.compact F.cutoff F.cutoff_smooth F.compact_contains
    F.parameterRadius F.parameterRadius_pos
    (fun b q ↦ by simpa only [Pi.zero_apply, zero_add] using F.coefficient b q)
    ε hε hπ (F.height a) F.frozenRadius F.frozenRadius_pos F.cutoff_free
    (F.antipode a) (F.swap a) (F.escape a input output u hu)

end TrineKleinHilbertHeightFamily

end JainFirst.Pairwise.TrineAmbient
