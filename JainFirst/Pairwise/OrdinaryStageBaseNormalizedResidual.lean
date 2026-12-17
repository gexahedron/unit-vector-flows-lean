module

public import JainFirst.Pairwise.OrdinaryStageBaseTubularChart
public import JainFirst.Pairwise.GraphVertexProductStripResidual
public import Mathlib.Topology.Algebra.Module.Equiv.Pi
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2FibreTransport

/-! The normalized product equation is the actual graph strip residual
in the physical product frame, throughout the dense smooth core. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.OrdinaryStageBase

open Floer GraphCoefficients JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
open JainFirst.Unconditional.PSS TrineReindex NativeTorusWeights TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "U₂" => EuclideanSpace ℝ (Fin 2)
local notation "W" => (Dart E → U₂)
local notation "Z" => (U₂ × (U₂ × U₂))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Square" => ChordInterval × ChordInterval
local notation "e" => JainFirst.Unconditional.PSS.vertexDartEquiv G φ
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable (r : V → ℝ) (hr : ∀ v, 0 < r v)
  (δ : ℝ) (P : V → Bool → ℝ → Submodule ℝ Z) (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "A" => baseStripNormalizedFibre G φ r hr
local notation "READ" => vertexEndReadEquiv G φ
local notation "X" => StripW1p δ (baseStripPlanes G φ P) p
local notation "X₀" v:max => StripW1p δ (P v) p
local notation "SRC" => baseStripNormalizedSource G φ r hr δ P p
local notation "T" => StripLp (E := W) p
local notation "T₀" => StripLp (E := Z) p

/-- Matching target coordinates with the same radius normalization. -/
def baseStripNormalizedTarget : T ≃L[ℝ] (V → T₀) :=
  (stripFibreTargetTransport A p).trans (stripPiTargetEquiv p)

local notation "Q" => baseStripNormalizedTarget G φ r hr p

theorem baseStripNormalizedTarget_ae (y : T) (v : V) :
    (Q) y v =ᵐ[μ] fun z ↦ (A) (y z) v := by
  let y' := stripFibreTargetTransport A p y
  have hy : y' =ᵐ[μ] fun z ↦ (A) (y z) := (A).toContinuousLinearMap.coeFn_compLpL y
  filter_upwards [stripPiTargetEquiv_ae p y' v,hy] with z hz hz'
  change stripPiTargetEquiv p y' v z = _
  rw [hz,hz']

/-- The product residual in normalized coordinates on the original graph
equation target. -/
def baseStripNormalizedSection (S : ∀ v, X₀ v → T₀) (x : X) : T :=
  (Q).symm (fun v ↦ S v ((SRC) x v))

theorem baseStripNormalizedSection_ae (S : ∀ v, X₀ v → T₀) (x : X) :
    (baseStripNormalizedSection G φ r hr δ P p S x : ℝ × ℝ → W) =ᵐ[μ] fun z ↦
      (A).symm (fun v ↦ S v ((SRC) x v) z) := by
  let y := baseStripNormalizedSection G φ r hr δ P p S x
  filter_upwards [ae_all_iff.2 (baseStripNormalizedTarget_ae G φ r hr p y)]
    with z hz
  change y z = (A).symm _
  apply (A).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext v
  have h := hz v
  change (Q) ((Q).symm (fun i ↦ S i ((SRC) x i))) v z = _ at h
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The assembled frame first reads true tangent blocks, applies the
local frames there, and then converts to the normalized graph fibre. -/
def baseStripNormalizedFrame (f : ∀ v, X₀ v → C(Square,TrineProduct))
    (F : ∀ v (x : X₀ v) (z : ℝ × ℝ), TangentSpace I₃ (stripMap (f v x) z) ≃L[ℝ] Z)
    (x : X) (z : ℝ × ℝ) :
    TangentSpace Iₛ (stripMap (baseStripNormalizedMap G φ r hr δ P p f x) z) ≃L[ℝ] W :=
  (READ).trans ((ContinuousLinearEquiv.piCongrRight (fun v ↦ F v ((SRC) x v) z)).trans (A).symm)

set_option maxHeartbeats 3200000 in
/-- In an actual graph chart the residual agrees with the local weighted
sections on every chosen smooth product state, not just at a zero. -/
theorem baseStripNormalizedSection_residual (D : V → StripData trineProductForm)
    (f : ∀ v, X₀ v → C(Square,TrineProduct))
    (F : ∀ v (x : X₀ v) (z : ℝ × ℝ), TangentSpace I₃ (stripMap (f v x) z) ≃L[ℝ] Z)
    (S : ∀ v, X₀ v → T₀) (x : X)
    (hs : ∀ v, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I₃ ∞
      (stripMap (f v ((SRC) x v))) Floer.closedStrip)
    (he : ∀ v, (S v ((SRC) x v) : ℝ × ℝ → Z) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • F v ((SRC) x v) z (stripResidual (D v) (f v ((SRC) x v)) z)) :
    (baseStripNormalizedSection G φ r hr δ P p S x : ℝ × ℝ → W) =ᵐ[μ] fun z ↦
      Real.exp (δ * |z.1|) • baseStripNormalizedFrame G φ r hr δ P p f F x z
        (stripResidual (vertexProductStripData G φ D)
          (baseStripNormalizedMap G φ r hr δ P p f x) z) := by
  let g := baseStripNormalizedMap G φ r hr δ P p f x
  have hg : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) Iₛ ∞ (stripMap g) Floer.closedStrip :=
    assembleMapC_smooth e (fun v ↦ piMap_smooth (hs v))
  filter_upwards [baseStripNormalizedSection_ae G φ r hr δ P p S x, ae_all_iff.2 he,
    stripOpen_ae] with z hz hz' ho
  let q : W := stripResidual (vertexProductStripData G φ D) g z
  let c := Real.exp (δ * |z.1|)
  let B : (V → Z) ≃L[ℝ] (V → Z) := ContinuousLinearEquiv.piCongrRight
    (fun v ↦ F v ((SRC) x v) z)
  have hB (v : V) : B ((READ) q) v = F v ((SRC) x v) z ((READ) q v) := rfl
  change _ = c • (A).symm (B ((READ) q))
  rw [hz, ← map_smul]
  apply congrArg (A).symm
  funext v
  have hv := vertexEndRead_stripResidual G φ D g hg v ho
  have hmap : tupleMap (blockMapC e v g) = f v ((SRC) x v) := by
    unfold g baseStripNormalizedMap
    rw [blockMapC_assemble,tupleMap_piMap]
  rw [hmap] at hv
  have hq : (READ) q v = stripResidual (D v) (f v ((SRC) x v)) z :=
    (vertexEndReadEquiv_apply G φ q v).trans hv
  change S v ((SRC) x v) z = c • B ((READ) q) v
  rw [hB, hq]
  exact hz' v

/-- The product residual has zero whenever the retained local sections do. -/
theorem baseStripNormalizedSection_zero (S : ∀ v, X₀ v → T₀) (x : X)
    (h : ∀ v, S v ((SRC) x v) = 0) : baseStripNormalizedSection G φ r hr δ P p S x = 0 := by
  rw [baseStripNormalizedSection, show (fun v ↦ S v ((SRC) x v)) = 0 from funext h, map_zero]

/-- The literal bounded product derivative on the original source and target. -/
def baseStripNormalizedDerivative (L : ∀ v, X₀ v →L[ℝ] T₀) : X →L[ℝ] T :=
  (Q).symm.toContinuousLinearMap.comp ((ContinuousLinearMap.piMap L).comp (SRC).toContinuousLinearMap)

/-- Differentiate the product of the actual chosen local section maps. -/
theorem baseStripNormalizedSection_hasFDerivAt {S : ∀ v, X₀ v → T₀}
    {L : ∀ v, X₀ v →L[ℝ] T₀} {x : X}
    (h : ∀ v, HasFDerivAt (S v) (L v) ((SRC) x v)) :
    HasFDerivAt (baseStripNormalizedSection G φ r hr δ P p S)
      (baseStripNormalizedDerivative G φ r hr δ P p L) x := by
  have hd : HasFDerivAt (fun y : ∀ v, X₀ v ↦ fun v ↦ S v (y v))
      (ContinuousLinearMap.piMap L) ((SRC) x) := by
    apply hasFDerivAt_pi.2
    intro v
    exact (h v).comp ((SRC) x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun v ↦ X₀ v) v).hasFDerivAt
  exact (Q).symm.toContinuousLinearMap.hasFDerivAt.comp x
    (hd.comp x (SRC).toContinuousLinearMap.hasFDerivAt)

/-- Surjectivity of the actual local derivatives passes to the product
derivative at the same analysis weight with the same trace completions. -/
theorem baseStripNormalizedDerivative_surjective (L : ∀ v, X₀ v →L[ℝ] T₀)
    (h : ∀ v, Surjective (L v)) : Surjective (baseStripNormalizedDerivative G φ r hr δ P p L) := by
  classical
  intro y
  choose x hx using fun v ↦ h v ((Q) y v)
  refine ⟨(SRC).symm x,?_⟩
  have he : ContinuousLinearMap.piMap L x = (Q) y := funext hx
  change (Q).symm (ContinuousLinearMap.piMap L ((SRC) ((SRC).symm x))) = y
  rw [ContinuousLinearEquiv.apply_symm_apply, he, ContinuousLinearEquiv.symm_apply_apply]

/-- Smoothness of the completed product map on the product of the
actual chosen local open regions. -/
theorem baseStripNormalizedSection_contDiffOn (S : ∀ v, X₀ v → T₀)
    (s : ∀ v, Set (X₀ v)) (h : ∀ v, ContDiffOn ℝ ∞ (S v) (s v)) :
    ContDiffOn ℝ ∞ (baseStripNormalizedSection G φ r hr δ P p S)
      (baseStripNormalizedRegion G φ r hr δ P p s) := by
  have hd : ContDiffOn ℝ ∞ (fun x : X ↦ fun v ↦ S v ((SRC) x v))
      (baseStripNormalizedRegion G φ r hr δ P p s) := by
    apply contDiffOn_pi.2
    intro v
    exact (h v).comp (((ContinuousLinearMap.proj v).comp
      (SRC).toContinuousLinearMap).contDiff.contDiffOn) (fun x hx ↦ hx v (mem_univ v))
  exact (Q).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hd

end JainFirst.Pairwise.OrdinaryStageBase

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedTarget

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedTarget_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedTarget_ae

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_ae

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedFrame

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_residual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_residual

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_zero

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedDerivative

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_hasFDerivAt

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedDerivative_surjective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedDerivative_surjective

/-- info: 'JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.OrdinaryStageBase.baseStripNormalizedSection_contDiffOn
