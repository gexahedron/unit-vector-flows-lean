module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWJointPhysicalCoefficients

/-! The one exact tagged compact set of full coefficient inputs,
including native fibre displacement, for the genuine joint window. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  {W : RetainedJointOriginalDiscW P δ}

local notation "OTag" => RetainedOrdinaryDiscTag P
local notation "TTag" => RetainedOriginalTrineDiscCarrier F aL
local notation "OB" => (RoundGraphSpatialJetFeatures E × ℝ)
local notation "TB" => (ℝ × TrineSpatialJetFeatures)
local notation "OF" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "TF" => TrineArcFibre
local notation "OI" => (OB × OF)
local notation "TI" => (TB × TF)
local notation "OC" => (Σ _ : OTag, OI)
local notation "TC" => (Σ _ : TTag, TI)
local notation "JC" => (OC ⊕ TC)
local notation "OTO" => (constantSigmaFeatureTopology OTag OI)
local notation "TTO" => (constantSigmaFeatureTopology TTag TI)
local notation "JTO" => (@instTopologicalSpaceSum OC TC OTO TTO)

namespace RetainedJointFinitePhysicalCoefficientPacket

variable (C : RetainedJointFinitePhysicalCoefficientPacket W)

def fullInputSupport (r : ℝ) : Set JC :=
  Sum.inl '' ((univ : Set OTag).sigma (fun j ↦
    (C.ordinary j).compactBackground ×ˢ closedBall (0:OF) r)) ∪
  Sum.inr '' ((univ : Set TTag).sigma (fun j ↦
    (C.localS j).compactBackground ×ˢ closedBall (0:TF) r))

theorem fullInputSupport_compact (r : ℝ) : @IsCompact JC JTO (C.fullInputSupport r) := by
  have hFin (s : Finset E) : Finite (RetainedOrdinaryDiscCarrier P s) :=
    finite_retainedOrdinaryDiscCarrier P s
  have : Finite OTag := by unfold RetainedOrdinaryDiscTag; infer_instance
  let : Finite TTag := W.trine_carrier_finite
  let : ProperSpace OF := FiniteDimensional.proper ℝ OF
  let : ProperSpace TF := FiniteDimensional.proper ℝ TF
  have h₀ : @IsCompact OC OTO ((univ : Set OTag).sigma (fun j ↦
      (C.ordinary j).compactBackground ×ˢ closedBall (0:OF) r)) :=
    isCompact_constantSigma_feature_union
      (fun j ↦ (C.ordinary j).compact.prod (isCompact_closedBall _ _))
  have h₁ : @IsCompact TC TTO ((univ : Set TTag).sigma (fun j ↦
      (C.localS j).compactBackground ×ˢ closedBall (0:TF) r)) :=
    isCompact_constantSigma_feature_union
      (fun j ↦ (C.localS j).compact.prod (isCompact_closedBall _ _))
  have ho : @Continuous OC JC OTO JTO Sum.inl := @continuous_inl OC TC OTO TTO
  have ht : @Continuous TC JC TTO JTO Sum.inr := @continuous_inr OC TC OTO TTO
  let : TopologicalSpace OC := OTO
  let : TopologicalSpace TC := TTO
  let : TopologicalSpace JC := JTO
  exact (h₀.image ho).union (h₁.image ht)

theorem mem_fullInputSupport_ordinary (r : ℝ) (j : OTag) (p : OI) :
    Sum.inl (⟨j,p⟩ : OC) ∈ C.fullInputSupport r ↔
      p ∈ (C.ordinary j).compactBackground ×ˢ closedBall 0 r := by
  constructor
  · rintro (⟨q,hq,he⟩ | ⟨q,hq,he⟩)
    · cases Sum.inl.inj he
      exact hq.2
    · cases he
  · intro hp
    exact Or.inl ⟨⟨j,p⟩,Set.mk_mem_sigma (mem_univ j) hp,rfl⟩

theorem mem_fullInputSupport_localS (r : ℝ) (j : TTag) (p : TI) :
    Sum.inr (⟨j,p⟩ : TC) ∈ C.fullInputSupport r ↔
      p ∈ (C.localS j).compactBackground ×ˢ closedBall 0 r := by
  constructor
  · rintro (⟨q,hq,he⟩ | ⟨q,hq,he⟩)
    · cases he
    · cases Sum.inr.inj he
      exact hq.2
  · intro hp
    exact Or.inr ⟨⟨j,p⟩,Set.mk_mem_sigma (mem_univ j) hp,rfl⟩

theorem ordinary_fullSupport_actual_domain {r : ℝ} (hr : r < C.radius)
    (j : OTag) (node ε : ℝ) (hε : 0 < ε) (p : OI)
    (hp : Sum.inl (⟨j,p⟩ : OC) ∈ C.fullInputSupport r) :
    p ∈ nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ
        (retainedNativeDiscAxes G φ axes εL j.1) (ordinaryDiscFaceCore j.2.2.2 node hε) := by
  obtain ⟨hp₁,hp₂⟩ := (C.mem_fullInputSupport_ordinary r j p).1 hp
  exact C.ordinary_actual_domain j node ε hε
    ⟨(C.ordinary j).subset_open hp₁,closedBall_subset_ball hr hp₂⟩

theorem localS_fullSupport_actual_domain {r : ℝ} (hr : r < C.radius)
    (j : TTag) (node ε : ℝ) (hε : 0 < ε) (p : TI)
    (hp : Sum.inr (⟨j,p⟩ : TC) ∈ C.fullInputSupport r) :
    p ∈ scaledTrineFaceFeatureDomain (TrineFace.preglue j.2.2 node hε) := by
  obtain ⟨hp₁,hp₂⟩ := (C.mem_fullInputSupport_localS r j p).1 hp
  exact C.localS_actual_domain j node ε hε
    ⟨(C.localS j).subset_open hp₁,closedBall_subset_ball hr hp₂⟩


/-- The actual, tag-dependent full coefficient domain contains one
compact set supporting all the genuine backgrounds on the common ball. -/
def FullInputSupportCertified (r : ℝ) : Prop :=
  @IsCompact JC JTO (C.fullInputSupport r) ∧
  (∀ (j : OTag) (node ε : ℝ) (hε : 0 < ε) (p : OI),
    Sum.inl (⟨j,p⟩ : OC) ∈ C.fullInputSupport r →
    p ∈ nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ
        (retainedNativeDiscAxes G φ axes εL j.1) (ordinaryDiscFaceCore j.2.2.2 node hε)) ∧
  (∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε) (p : TI),
    Sum.inr (⟨j,p⟩ : TC) ∈ C.fullInputSupport r →
    p ∈ scaledTrineFaceFeatureDomain (TrineFace.preglue j.2.2 node hε)) ∧
  (∀ (j : OTag) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    ∀ z ∈ Floer.closedStrip, ∀ v ∈ closedBall (0:OF) r,
      Sum.inl (⟨j,(ordinaryActualScaledBackground W j node ε hε z,v)⟩ : OC) ∈ C.fullInputSupport r) ∧
  (∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    ∀ z ∈ Floer.closedStrip, ∀ v ∈ closedBall (0:TF) r,
      Sum.inr (⟨j,(trineActualScaledBackground W j node ε hε z,v)⟩ : TC) ∈ C.fullInputSupport r)

theorem fullInputSupport_certified {r : ℝ} (hr : r < C.radius) :
    C.FullInputSupportCertified r := by
  refine ⟨C.fullInputSupport_compact r,C.ordinary_fullSupport_actual_domain hr,
    C.localS_fullSupport_actual_domain hr,?_,?_⟩
  · intro j node ε hε hε₁ z hz v hv
    exact (C.mem_fullInputSupport_ordinary r j _).2
      ⟨C.ordinary_background j node ε hε hε₁ hz,hv⟩
  · intro j node ε hε hε₁ z hz v hv
    exact (C.mem_fullInputSupport_localS r j _).2
      ⟨C.localS_background j node ε hε hε₁ hz,hv⟩

end RetainedJointFinitePhysicalCoefficientPacket

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointFinitePhysicalCoefficientPacket.fullInputSupport_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointFinitePhysicalCoefficientPacket.fullInputSupport_compact

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointFinitePhysicalCoefficientPacket.ordinary_fullSupport_actual_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointFinitePhysicalCoefficientPacket.ordinary_fullSupport_actual_domain

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointFinitePhysicalCoefficientPacket.localS_fullSupport_actual_domain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointFinitePhysicalCoefficientPacket.localS_fullSupport_actual_domain

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointFinitePhysicalCoefficientPacket.fullInputSupport_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointFinitePhysicalCoefficientPacket.fullInputSupport_certified

end JainFirst.Unconditional.DiscNonlinear
