module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreNorm
import Mathlib.Analysis.Normed.Operator.Extend

/-! A bounded extension of the same original fixed-scale, plateau-only
ordinary disc arm. The density is in the literal completed real space
of curved-trace disc jets. Only the given physical source equivalence
changes the coordinates of the output. There is no bound independent
of scale, nor any comparison across the cutoff transition. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μS" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jD" => surfaceJet compactDiscNorm Floer.closedDisc

/-- The actual real core embeds densely in the old traced compact
source. Its image in raw L⁴ equals the original `SurfaceW1p` generators,
so the real span creates no additional boundary traces. -/
theorem ordinaryDiscArmSmoothGenerators_denseRange {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (planes : ℂ → Submodule ℝ Y) :
    DenseRange (ordinaryDiscArmSmoothGenerators planes).subtype := by
  let Raw := Lp (Y × Y × Y) 4 μD
  let W₀ := RealCompactDiscW1p (p := 4) planes
  let C₀ : Submodule ℝ W₀ := ordinaryDiscArmSmoothGenerators planes
  let ι₀ : C₀ →ₗ[ℝ] W₀ := C₀.subtype
  let A : Set Raw := {r | ∃ ξ : ℂ → Y, ContDiffOn ℝ ∞ ξ Floer.closedDisc ∧
    HasCompactSupport ξ ∧ (∀ (_ : Unit) (w : ℂ), w ∈ discBoundary → ξ w ∈ planes w) ∧
    (r : ℂ → Y × Y × Y) =ᵐ[μD] jD ξ}
  let C : Submodule ℝ Raw := C₀.map W₀.subtype
  have hW : W₀ = (Submodule.span ℝ A).topologicalClosure := rfl
  have hCarrier : (C : Set Raw) = A := by
    ext r
    constructor
    · rintro ⟨v,hv,hr⟩
      change v.val = r at hr
      obtain ⟨ξ,hξ,hc,hp,hj⟩ := hv
      refine ⟨ξ,hξ,hc,fun _ w hw ↦ hp w hw,?_⟩
      rw [← hr]
      exact hj
    · intro hr
      have hvW : r ∈ W₀ := by
        rw [hW]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span hr)
      let v : W₀ := ⟨r,hvW⟩
      obtain ⟨ξ,hξ,hc,hp,hj⟩ := hr
      exact ⟨v,⟨ξ,hξ,hc,fun w hw ↦ hp () w hw,hj⟩,rfl⟩
  have hImage : (Subtype.val : W₀ → Raw) '' Set.range ι₀ = (C : Set Raw) := by
    ext r
    constructor
    · rintro ⟨v,⟨u,hu⟩,hr⟩
      change u.val = v at hu
      exact ⟨v,hu ▸ u.property,hr⟩
    · rintro ⟨v,hv,hr⟩
      exact ⟨v,⟨⟨v,hv⟩,rfl⟩,hr⟩
  have hSpan : Submodule.span ℝ A = C := by
    rw [← hCarrier]
    exact Submodule.span_eq C
  intro v
  change v ∈ closure (Set.range ι₀)
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,hImage,hCarrier]
  change v.val ∈ closure A
  have hv := v.property
  change v.val ∈ W₀ at hv
  rw [hW,hSpan] at hv
  change v.val ∈ closure (C : Set Raw) at hv
  simpa only [hCarrier] using hv

/-- Application of the pinned bounded-extension API at abstract normed
types, before unfolding the actual chart's two weighted closures. -/
private theorem boundedExtensionOfDenseSubmodule {D X : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : Submodule ℝ D) (U : B →ₗ[ℝ] X) (hDense : DenseRange B.subtype)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ v : B, ‖U v‖ ≤ C * ‖v‖) :
    ∃ L : D →L[ℝ] X, ‖L‖ ≤ C ∧
      (∀ v : B, L v.val = U v) ∧
      ∀ M : D →L[ℝ] X, (∀ v : B, M v.val = U v) → M = L := by
  let ι : B →ₗ[ℝ] D := B.subtype
  have hNorm (v : B) : ‖U v‖ ≤ C * ‖ι v‖ := hBound v
  let L : D →L[ℝ] X :=
    LinearMap.extendOfNorm (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
      (E := ↥B) (Eₗ := D) (F := X) U ι
  refine ⟨L,?_,?_,?_⟩
  · exact LinearMap.opNorm_extendOfNorm_le (f := U) (e := ι) hDense hC hNorm
  · intro v
    exact LinearMap.extendOfNorm_eq (f := U) (e := ι) hDense ⟨C,hNorm⟩ v
  · intro M hM
    have hComp : M.toLinearMap.comp ι = U := by
      apply LinearMap.ext
      intro v
      change M v.val = U v
      exact hM v
    exact (LinearMap.extendOfNorm_unique (f := U) (e := ι) hDense C hNorm M hComp).symm

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "Dt" => Dart E
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))

variable (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s)
  (old : MarkedDisc (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
    (potentialProductStructure (Dart E)) 1 c.2.2.1.val)
  {planesD : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (S : GraphDiscSection (p := 4) planesD (potentialProductStructure (Dart E))
    old.map.val.toFun (sideBrane G.vertexConstraint (edgeStage s) c.2.1))
  (f : DiscAutomorphism) (node ε : ℝ) (hε : 0 < ε)

local notation "side" => c.2.1
local notation "q" => ordinaryMarkedDiscArmSource s c f node ε
local notation "Qₓ" => W.ordinaryMeasured s c node ε hε
local notation "Vdisc" => RealCompactDiscW1p (p := 4) planesD
local notation "CoreD" => ordinaryDiscArmSmoothGenerators planesD
local notation "Xold" => StripW1p δ (Qₓ).native.chart.planes 4
local notation "Xmeas" => FaceConformalW1p side node ε δ (Qₓ).native.chart.planes
local notation "Bside" =>
  (if c.2.1 then nativeStageBrane s else graphBranes G φ Floer.V2.Label.vertex)

/-- Extend precisely the supplied original core-linear disc arm,
using its own fixed marked source witness and its plateau norm bound.
The output in measured coordinates is the very same map transported
through the fixed actual Q source equivalence. The extension is
uniquely determined by agreement on the original traced generators. -/
theorem exists_ordinaryMarkedDiscArm_plateau_core_extension_of_source
    (hGeom : GraphDiscPhysicalGeometry Bside
      (ordinaryMarkedDiscArmCastSupport (ordinaryMarkedDiscArm_originalSupport (G := G) (φ := φ) s side) S))
    (hDomains : W.PhysicalDomains)
    (hqSm : ContDiffOn ℝ ∞ q Floer.closedStrip)
    (hq : MapsTo q Floer.closedStrip Floer.closedDisc)
    (hOld : EqOn (fun z : Point ↦ chordFlow (P.data s) (sideTime side) z.2 (old.map.val (q z)))
      (stripMap ((Qₓ).map 0)) Floer.closedStrip)
    (κ : Point → ℝ) (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ)
    (hκCore : Function.support κ ⊆ {z | ‖sideCoordinate side node z‖ < 1 / 8})
    (R : Vdisc →L[ℝ] C(Floer.closedDisc,Fibre))
    (hR : ∀ (ξ : ℂ → Fibre) (v : Vdisc), ContDiffOn ℝ ∞ ξ Floer.closedDisc →
      (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μD] jD ξ → ∀ w : Floer.closedDisc, R v w = ξ w)
    (U : CoreD →ₗ[ℝ] Xold)
    (hU : ∀ v : CoreD,
      ((U v).val : Point → Fibre × Fibre × Fibre) =ᵐ[μS]
        stripJet δ (ordinaryMarkedDiscArmCoreValue W s c old S f node ε hε R hq κ v.val)) :
    ∃ (C : ℝ) (L₀ : Vdisc →L[ℝ] Xold) (Lε : Vdisc →L[ℝ] Xmeas),
      0 ≤ C ∧ ‖L₀‖ ≤ C ∧ ‖Lε‖ ≤ ‖(Qₓ).sourceEquiv.toContinuousLinearMap‖ * C ∧
      (∀ v : Vdisc, (Qₓ).sourceEquiv.symm (Lε v) = L₀ v) ∧
      (∀ v : CoreD, L₀ v.val = U v) ∧
      ∀ M : Vdisc →L[ℝ] Xold, (∀ v : CoreD, M v.val = U v) → M = L₀ := by
  obtain ⟨C,hC,hBound⟩ := exists_ordinaryMarkedDiscArm_plateau_core_norm_of_source
    W s c old S f node ε hε hGeom hDomains hqSm hq hOld κ hκ hκc hκCore R hR U hU
  let : CompleteSpace Xold := Submodule.topologicalClosure.completeSpace _
  have hDense : DenseRange (ordinaryDiscArmSmoothGenerators planesD).subtype :=
    ordinaryDiscArmSmoothGenerators_denseRange planesD
  obtain ⟨L₀,hL₀,hAgree,hUnique⟩ := boundedExtensionOfDenseSubmodule
    (ordinaryDiscArmSmoothGenerators planesD) U hDense hC hBound
  let Lε : Vdisc →L[ℝ] Xmeas := (Qₓ).sourceEquiv.toContinuousLinearMap.comp L₀
  have hLε : ‖Lε‖ ≤ ‖(Qₓ).sourceEquiv.toContinuousLinearMap‖ * C :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hL₀ (ContinuousLinearMap.opNorm_nonneg _))
  refine ⟨C,L₀,Lε,hC,hL₀,hLε,?_,hAgree,hUnique⟩
  intro v
  change (Qₓ).sourceEquiv.symm ((Qₓ).sourceEquiv (L₀ v)) = L₀ v
  exact (Qₓ).sourceEquiv.symm_apply_apply _

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryDiscArmSmoothGenerators_denseRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryDiscArmSmoothGenerators_denseRange
/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_core_extension_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_core_extension_of_source
