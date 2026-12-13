module

public import JainFirst.Unconditional.RelativeParameterRegularity.CompactResidual
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactConstruction
public import JainFirst.ParametricTransversality
public import TauCeti.Analysis.Fredholm.Stabilization
public import TauCeti.Analysis.Fredholm.Parametric
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import all JainFirst.Unconditional.RelativeHomotopyChartCover.NativeCarrier

/-!
# State index lower bound at a represented finite compact neck

At the supplied zero the regular derivative D retains the one real neck
direction and fixes the selected Hilbert parameter. Its state part L fixes
both parameters. We neither move the centre to the represented point nor
assert that the state part is onto.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

open JainFirst.Unconditional.RelativeContinuationFredholm
  JainFirst.Unconditional.RelativeHomotopyChartCover

open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.RelativeIdentityRegularity JainFirst.Native.StripAnalysis
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 9600000
set_option synthInstance.maxSize 1024

local instance heldFiniteNeckIndexLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)

local instance heldFiniteNeckIndexStateNormedSpace (index : Type) [Fintype index]
    (weight : ℝ) (boundaryPlanes : Bool → ℝ → Submodule ℝ (index → R²)) :
    NormedSpace ℝ (StripW1p weight boundaryPlanes 4) :=
  Submodule.normedSpace (𝕜 := ℝ) (R := ℝ) (StripW1p weight boundaryPlanes 4)

/-- Restrict an onto Fredholm operator to the states. The omitted real
direction accounts for exactly one unit of index. -/
private theorem held_finite_neck_column {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : X × ℝ →L[ℝ] Y} {k : ℤ} (hD : D.IsFredholm)
    (hi : D.index = k + 1) (hSur : Surjective D) :
    (D.comp (ContinuousLinearMap.inl ℝ X ℝ)).IsFredholm ∧
    (D.comp (ContinuousLinearMap.inl ℝ X ℝ)).index = k ∧
    -1 ≤ (D.comp (ContinuousLinearMap.inl ℝ X ℝ)).index := by
  let I := ContinuousLinearMap.id ℝ X
  let S := ContinuousLinearMap.inl ℝ X ℝ
  let R := I.coprod (0 : ℝ →L[ℝ] X)
  have hI : I.IsFredholm := ContinuousLinearMap.IsFredholm.id
  have hR : R.IsFredholm := hI.coprod_of_finiteDimensional (0 : ℝ →L[ℝ] X)
  have hRS : R.comp S = I := by
    apply ContinuousLinearMap.ext
    intro x
    change x + (0 : X) = x
    exact add_zero x
  have hS : S.IsFredholm := by
    apply hR.comp_iff_right.mp
    rw [hRS]
    exact hI
  let L := D.comp S
  let B := D.comp (ContinuousLinearMap.inr ℝ X ℝ)
  have hL : L.IsFredholm := hD.comp hS
  have hc : L.coprod B = D := by
    apply ContinuousLinearMap.ext
    rintro ⟨x,t⟩
    change D (x,0) + D (0,t) = D (x,t)
    have hxt : (x,(0 : ℝ)) + ((0 : X),t) = (x,t) := Prod.ext (add_zero x) (zero_add t)
    exact (_root_.map_add D (x,0) (0,t)).symm.trans (congrArg D hxt)
  have hidx : D.index = L.index + 1 := by
    have := hL.finite_ker
    have := hL.finite_coker
    have e := L.index_coprod B
    rw [hc] at e
    simpa using e
  have h0 : 0 ≤ D.index := by
    rw [D.index_of_surjective hSur]
    exact Int.natCast_nonneg _
  change L.IsFredholm ∧ L.index = k ∧ -1 ≤ L.index
  exact ⟨hL, by omega, by omega⟩

section Compact

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)
local notation "Fibre" => Dart Edge → R²
local notation "Parameter" => ℝ × HilbertParameters

variable (low high : BraneData (sphereProductModel (Dart Edge)) (Dart Edge → UnitSphere))
  {A B : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) A B)
  (Qr : CompactContinuationFamily (E := Edge) B A)
  (bf br : HilbertParameters) (δ : ℝ)
  (L₀ L₁ : Set (Dart Edge → UnitSphere))
  (input output : HamiltonianChord A L₀ L₁)

local notation "Fam" => (fun q : Parameter ↦
  selectedCompactRelativeData Qf Qr bf br (Prod.fst q) (Prod.snd q))
local notation "Lo" => (fun (_ : Parameter) (_ : ChordInterval) ↦ L₀)
local notation "Hi" => (fun (_ : Parameter) (_ : ChordInterval) ↦ L₁)

/-- On the supplied chart from CompactRegularAt, keep the full marked zero,
physical map and selected time and parameter. In particular this applies at
every positive finite neck, without requiring the centre parameter to agree. -/
theorem compact_finite_neck_state_index_lower_bound
    (τ : ℝ) (c : HilbertParameters)
    (w : ContinuationStrip (Fam (τ,c)) (Lo (τ,c)) (Hi (τ,c)) input.val output.val)
    (r : Parameter)
    (j₀ : SmoothEmbedding low.model Model ∞ low.carrier Target)
    (j₁ : SmoothEmbedding high.model Model ∞ high.carrier Target)
    (u : ContinuationStrip (Fam r) (fun _ ↦ range j₀) (fun _ ↦ range j₁) input.val output.val)
    (P : RetainedCompactSectionConstruction Qf Qr bf br r j₀ j₁ u δ)
    (N : Set ((StripW1p δ P.reference.planes 4) × Parameter))
    (hN : N ⊆ P.reference.tube.region ×ˢ compactNeckNeighborhood r.1)
    (C : OriginalZeroChart (nativeTime Fam Lo Hi input.val output.val)
      (nativeParameter Fam Lo Hi input.val output.val) (nativeMap Fam Lo Hi input.val output.val)
      P.sectionMap (fun x : StripW1p δ P.reference.planes 4 × Parameter ↦
        P.reference.tube.map x.1) N)
    (hz : C.RegularAt (P.linearization.index + 1) (nativePoint Fam Lo Hi input.val output.val (τ,c) w)) :
    ∃ q : {x : (StripW1p δ P.reference.planes 4) × Parameter // x ∈ N ∧ P.sectionMap x = 0},
      (C.zeroHomeomorph q).val = nativePoint Fam Lo Hi input.val output.val (τ,c) w ∧
      q.val.2 = (τ,c) ∧ P.reference.tube.map q.val.1 = w.map ∧
      let D : (StripW1p δ P.reference.planes 4) × ℝ →L[ℝ] StripLp (E := Fibre) 4 :=
        fderiv ℝ (fun x : (StripW1p δ P.reference.planes 4) × ℝ ↦
          P.sectionMap (x.1,(x.2,c))) (q.val.1,τ)
      let L : StripW1p δ P.reference.planes 4 →L[ℝ] StripLp (E := Fibre) 4 :=
        fderiv ℝ (fun y : StripW1p δ P.reference.planes 4 ↦
          P.sectionMap (y,(τ,c))) q.val.1
      D.IsFredholm ∧ D.index = P.linearization.index + 1 ∧ Surjective D ∧
      L = D.comp (ContinuousLinearMap.inl ℝ (StripW1p δ P.reference.planes 4) ℝ) ∧
      L.IsFredholm ∧ L.index = P.linearization.index ∧ -1 ≤ L.index := by
  let b : Parameter := (τ,c)
  obtain ⟨q,hq,ht,hc,hmap,hreg⟩ := hz
  have hp : b = q.val.2 := Prod.ext ht hc
  have hm : w.map = P.reference.tube.map q.val.1 := hmap
  obtain ⟨_,hs,_,_⟩ := P.nativeSection
  have hsN : ContDiffOn ℝ ∞ P.sectionMap N :=
    hs.mono fun _ hx ↦ ⟨(hN hx).1,mem_univ _⟩
  have hd : DifferentiableAt ℝ P.sectionMap q.val :=
    (hsN.contDiffAt (C.sourceDomain_open.mem_nhds q.property.1)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ P.sectionMap (q.val.1,b) := by
    rw [hp]
    exact hd
  let g : (StripW1p δ P.reference.planes 4) × ℝ → StripLp (E := Fibre) 4 :=
    fun x ↦ P.sectionMap (x.1,(x.2,b.2))
  have hj : DifferentiableAt ℝ
      (fun x : StripW1p δ P.reference.planes 4 × ℝ ↦ (x.1,(x.2,b.2))) (q.val.1,b.1) :=
    differentiableAt_fst.prodMk (differentiableAt_snd.prodMk (differentiableAt_const b.2))
  have hg : DifferentiableAt ℝ g (q.val.1,b.1) := hd'.comp (q.val.1,b.1) hj
  have heq : fderiv ℝ (fun y ↦ P.sectionMap (y,b)) q.val.1 =
      (fderiv ℝ g (q.val.1,b.1)).comp (ContinuousLinearMap.inl ℝ (StripW1p δ P.reference.planes 4) ℝ) :=
    JainFirst.fderiv_fixedParameter (f := g) (x := q.val.1) (p := b.1) hg
  have hF : (fderiv ℝ g (q.val.1,b.1)).IsFredholm := hreg.1
  have hI : (fderiv ℝ g (q.val.1,b.1)).index = P.linearization.index + 1 := hreg.2.1
  have hSur : Surjective (fderiv ℝ g (q.val.1,b.1)) := hreg.2.2
  have hState := held_finite_neck_column hF hI hSur
  rw [← heq] at hState
  exact ⟨q,hq,hp.symm,hm.symm,hF,hI,hSur,heq,hState⟩

end Compact
end JainFirst.Unconditional.RelativeParameterRegularity

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.compact_finite_neck_state_index_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeParameterRegularity.compact_finite_neck_state_index_lower_bound
