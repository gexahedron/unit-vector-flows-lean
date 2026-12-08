module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryPhysicalCoefficientWindow
public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWTrineFinitePhysicalWindow
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointCoeffDomain
public import JainFirst.Unconditional.DiscNonlinear.CompletedTrineFaceScaledPhysicalDomainIdentity
public import Mathlib.Topology.Constructions.SumProd

/-! One finite tagged compact neighbourhood for the actual ordinary
and local-S physical coefficients of the same selected W, with its
literal regional equation retained in each component. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "OTag" => RetainedOrdinaryDiscTag P
local notation "TTag" => RetainedOriginalTrineDiscCarrier F aL
local notation "OB" => (RoundGraphSpatialJetFeatures E × ℝ)
local notation "TB" => (ℝ × TrineSpatialJetFeatures)
local notation "OF" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "TF" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "OC" => (Σ _ : OTag, OB)
local notation "TC" => (Σ _ : TTag, TB)
local notation "JC" => (OC ⊕ TC)
local notation "OTO" => (constantSigmaFeatureTopology OTag OB)
local notation "TTO" => (constantSigmaFeatureTopology TTag TB)
local notation "JTO" => (@instTopologicalSpaceSum OC TC OTO TTO)

local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)
local notation "A[" j "]" => retainedNativeDiscAxes G φ axes εL j.1
local notation "b₀[" j "]" => ordinaryDiscFaceCore j.2.2.2 0 (one_pos : (0:ℝ)<1)

/-- The true domain at the fixed midpoint is exactly the domain of
every actual ordinary insertion of this same tag. -/
private theorem ordinaryFixedPhysicalDomain_eq_actual (hw : StageWeight G φ P δ)
    (j : OTag) (node ε : ℝ) (hε : 0 < ε) :
    ordinaryFixedPhysicalDomain j = nativeDiscScaledSpatialPrimary (E := E) ⁻¹'
      mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A[j]) (ordinaryDiscFaceCore j.2.2.2 node hε) := by
  have hH := retainedNativeDiscAxes_hamiltonian hw j.2.1
  have hm : (b₀[j]).straightened (A[j]) o =
      (ordinaryDiscFaceCore j.2.2.2 node hε).straightened (A[j]) o :=
    (ordinaryDiscFace_straightened_transport_midpoint j.2.2.2 hH 0 one_pos).trans
      (ordinaryDiscFace_straightened_transport_midpoint j.2.2.2 hH node hε).symm
  unfold ordinaryFixedPhysicalDomain
  rw [nativeDiscSpatialCoefficientDomain_eq_of_midpoint G φ (A[j]) (b₀[j])
    (ordinaryDiscFaceCore j.2.2.2 node hε) hm]

private theorem trineFixedPhysicalDomain_eq_actual (hεL : 0 < εL) (hπ : εL < Real.pi)
    (j : TTag) (node ε : ℝ) (hε : 0 < ε) :
    trineFixedPhysicalDomain j = scaledTrineFaceFeatureDomain (TrineFace.preglue j.2.2 node hε) := by
  let f₀ := TrineFace.preglue j.2.2 0 (one_pos : (0:ℝ)<1)
  let f := TrineFace.preglue j.2.2 node hε
  have hm : f₀ o = f o :=
    (preglue_spatial_midpoint_eq_original_chord hεL hπ j.2.2 0 one_pos).trans
      (preglue_spatial_midpoint_eq_original_chord hεL hπ j.2.2 node hε).symm
  exact scaledTrineFaceFeatureDomain_eq_of_midpoint f₀ f hm

/-- A single compact tagged background set and one literal fibre ball
for both arms of the actual W. Componentwise smoothness on the given
neighbourhood and the full measured equations are in the row fields. -/
structure RetainedJointFinitePhysicalCoefficientPacket (W : RetainedJointOriginalDiscW P δ) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : radius < W.radius
  ordinary : ∀ j : OTag, ActualFiniteFaceCoefficientWindow radius
    (ordinaryFixedPhysicalPrincipal j) (ordinaryFixedPhysicalZeroth j)
  localS : ∀ j : TTag, ActualFiniteFaceCoefficientWindow radius
    (trineFixedPhysicalPrincipal j) (trineFixedPhysicalZeroth j)
  ordinary_background : ∀ (j : OTag) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    MapsTo (ordinaryActualScaledBackground W j node ε hε) Floer.closedStrip
      (ordinary j).compactBackground
  localS_background : ∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
    MapsTo (trineActualScaledBackground W j node ε hε) Floer.closedStrip (localS j).compactBackground
  ordinary_readback : ∀ j : OTag, Nonempty (OrdinaryFinitePhysicalCoefficientRow W j radius)
  localS_readback : ∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε),
    let Q := W.trineMeasured j.1 j.2.1 j.2.2 node ε hε
    let β := trineActualScaledBackground W j node ε hε
    ∀ b ∈ Q.region, (Q.equation b : Point → TF) =ᵐ[faceConformalMeasure j.2.1 node ε] fun z ↦
      (Q.measuredJets b z).2.1 +
        trineFixedPhysicalPrincipal j (β z,Q.readValue b z) (Q.measuredJets b z).2.2 +
        Real.exp (δ * |z.1|) • trineFixedPhysicalZeroth j (β z,Q.readValue b z)
  ordinary_true_domain : ∀ j,
    (ordinary j).openBackground ×ˢ ball (0 : OF) radius ⊆ ordinaryFixedPhysicalDomain j
  localS_true_domain : ∀ j,
    (localS j).openBackground ×ˢ ball (0 : TF) radius ⊆ trineFixedPhysicalDomain j
  ordinary_actual_domain : ∀ (j : OTag) (node ε : ℝ) (hε : 0 < ε),
    (ordinary j).openBackground ×ˢ ball (0 : OF) radius ⊆
      nativeDiscScaledSpatialPrimary (E := E) ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ
        (retainedNativeDiscAxes G φ axes εL j.1) (ordinaryDiscFaceCore j.2.2.2 node hε)
  localS_actual_domain : ∀ (j : TTag) (node ε : ℝ) (hε : 0 < ε),
    (localS j).openBackground ×ˢ ball (0 : TF) radius ⊆
      scaledTrineFaceFeatureDomain (TrineFace.preglue j.2.2 node hε)
  compactSupport : Set JC
  openSupport : Set JC
  support_compact : @IsCompact JC JTO compactSupport
  support_isOpen : @IsOpen JC JTO openSupport
  compact_subset_open : compactSupport ⊆ openSupport
  ordinary_compact_tag : ∀ j z,
    Sum.inl (⟨j,z⟩ : OC) ∈ compactSupport ↔ z ∈ (ordinary j).compactBackground
  ordinary_open_tag : ∀ j z,
    Sum.inl (⟨j,z⟩ : OC) ∈ openSupport ↔ z ∈ (ordinary j).openBackground
  localS_compact_tag : ∀ j z,
    Sum.inr (⟨j,z⟩ : TC) ∈ compactSupport ↔ z ∈ (localS j).compactBackground
  localS_open_tag : ∀ j z,
    Sum.inr (⟨j,z⟩ : TC) ∈ openSupport ↔ z ∈ (localS j).openBackground

/-- The compact tagged physical coefficient family of the original W.
No chart, measure, derivative slot, datum or preglue is reselected. -/
theorem RetainedJointOriginalDiscW.exists_joint_finite_physical_coefficient_packet
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ)
    (hεL : 0 < εL) (hπ : εL < Real.pi) (hW : W.PhysicalDomains) :
    Nonempty (RetainedJointFinitePhysicalCoefficientPacket W) := by
  classical
  obtain ⟨O⟩ := W.exists_ordinary_uniform_frame_packet hw
  let r := min O.radius (W.radius/2)
  have hr : 0 < r := lt_min O.radius_pos (half_pos W.radius_pos)
  have hrO : r ≤ O.radius := min_le_left _ _
  have hrW : r < W.radius := hrO.trans_lt O.radius_lt
  have hOrd (j : OTag) := W.exists_ordinary_finite_physical_coefficient_window O hr hrO j
  have hTr (j : TTag) :=
    W.exists_trine_finite_physical_coefficient_window hεL hπ hW hrW j
  let RO (j : OTag) := Classical.choose (hOrd j)
  let RT (j : TTag) := Classical.choose (hTr j)
  let KO : Set OC := (univ : Set OTag).sigma (fun j ↦ (RO j).compactBackground)
  let KT : Set TC := (univ : Set TTag).sigma (fun j ↦ (RT j).compactBackground)
  let UO : Set OC := (univ : Set OTag).sigma (fun j ↦ (RO j).openBackground)
  let UT : Set TC := (univ : Set TTag).sigma (fun j ↦ (RT j).openBackground)
  let A : Set JC := Sum.inl '' KO ∪ Sum.inr '' KT
  let U : Set JC := Sum.inl '' UO ∪ Sum.inr '' UT
  have hFin (s : Finset E) : Finite (RetainedOrdinaryDiscCarrier P s) :=
    finite_retainedOrdinaryDiscCarrier P s
  have : Finite OTag := by unfold RetainedOrdinaryDiscTag; infer_instance
  let : Finite TTag := W.trine_carrier_finite
  have hKO : @IsCompact OC OTO KO := isCompact_constantSigma_feature_union (fun j ↦ (RO j).compact)
  have hKT : @IsCompact TC TTO KT := isCompact_constantSigma_feature_union (fun j ↦ (RT j).compact)
  have hUO : @IsOpen OC OTO UO := isOpen_constantSigma_feature_union (fun j ↦ (RO j).isOpen)
  have hUT : @IsOpen TC TTO UT := isOpen_constantSigma_feature_union (fun j ↦ (RT j).isOpen)
  have hInl : @Continuous OC JC OTO JTO Sum.inl := @continuous_inl OC TC OTO TTO
  have hInr : @Continuous TC JC TTO JTO Sum.inr := @continuous_inr OC TC OTO TTO
  have hAO : @IsOpen JC JTO (Sum.inl '' UO) := @isOpenMap_inl OC TC OTO TTO UO hUO
  have hAT : @IsOpen JC JTO (Sum.inr '' UT) := @isOpenMap_inr OC TC OTO TTO UT hUT
  let : TopologicalSpace OC := OTO
  let : TopologicalSpace TC := TTO
  let : TopologicalSpace JC := JTO
  have hA : @IsCompact JC JTO A := (hKO.image hInl).union (hKT.image hInr)
  have hU : @IsOpen JC JTO U := hAO.union hAT
  have hLocO : KO ⊆ UO := fun a ha ↦ ⟨ha.1,(RO a.1).subset_open ha.2⟩
  have hLocT : KT ⊆ UT := fun a ha ↦ ⟨ha.1,(RT a.1).subset_open ha.2⟩
  have hAU : A ⊆ U := union_subset_union (image_mono hLocO) (image_mono hLocT)
  refine ⟨⟨r,hr,hrW,RO,RT,
    (fun j ↦ (Classical.choose_spec (hOrd j)).2),(fun j ↦ (Classical.choose_spec (hTr j)).2),
    (fun j ↦ W.exists_ordinary_finite_physical_coefficient_row hw hW O hr hrO j),
    (fun j node ε hε ↦ W.trinePhysicalEquation_ae_fixed_midpoint hεL hπ hW j node ε hε),
    (fun j ↦ (Classical.choose_spec (hOrd j)).1),(fun j ↦ (Classical.choose_spec (hTr j)).1),
    ?_,?_,A,U,hA,hU,hAU,?_,?_,?_,?_⟩⟩
  · intro j node ε hε
    rw [← ordinaryFixedPhysicalDomain_eq_actual hw j node ε hε]
    exact (Classical.choose_spec (hOrd j)).1
  · intro j node ε hε
    rw [← trineFixedPhysicalDomain_eq_actual hεL hπ j node ε hε]
    exact (Classical.choose_spec (hTr j)).1
  · intro j z
    constructor
    · rintro (⟨p,hp,he⟩ | ⟨p,hp,he⟩)
      · cases Sum.inl.inj he
        exact hp.2
      · cases he
    · intro hz
      exact Or.inl ⟨⟨j,z⟩,Set.mk_mem_sigma (mem_univ j) hz,rfl⟩
  · intro j z
    constructor
    · rintro (⟨p,hp,he⟩ | ⟨p,hp,he⟩)
      · cases Sum.inl.inj he
        exact hp.2
      · cases he
    · intro hz
      exact Or.inl ⟨⟨j,z⟩,Set.mk_mem_sigma (mem_univ j) hz,rfl⟩
  · intro j z
    constructor
    · rintro (⟨p,hp,he⟩ | ⟨p,hp,he⟩)
      · cases he
      · cases Sum.inr.inj he
        exact hp.2
    · intro hz
      exact Or.inr ⟨⟨j,z⟩,Set.mk_mem_sigma (mem_univ j) hz,rfl⟩
  · intro j z
    constructor
    · rintro (⟨p,hp,he⟩ | ⟨p,hp,he⟩)
      · cases he
      · cases Sum.inr.inj he
        exact hp.2
    · intro hz
      exact Or.inr ⟨⟨j,z⟩,Set.mk_mem_sigma (mem_univ j) hz,rfl⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_joint_finite_physical_coefficient_packet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_joint_finite_physical_coefficient_packet

end JainFirst.Unconditional.DiscNonlinear
