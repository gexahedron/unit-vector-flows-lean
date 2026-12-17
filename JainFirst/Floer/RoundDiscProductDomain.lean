module

public import JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscProductRawCoordinates
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.NativeInterface.V2.Decorated

/-!
# Products of the actual completed smooth disc carriers

The raw generators split and rejoin as genuine smooth compactly supported
fields, with the original moving boundary condition at every point.
The bounded coordinate maps therefore act in both directions on the
actual closed spans, constructing rather than assuming the product
decomposition of the native domains.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 155000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "Raw(" X ")" => Lp (X × X × X) p μ
local notation "fstL" => ContinuousLinearMap.fst ℝ E F
local notation "sndL" => ContinuousLinearMap.snd ℝ E F
local notation "inlL" => ContinuousLinearMap.inl ℝ E F
local notation "inrL" => ContinuousLinearMap.inr ℝ E F

/-- The actual smooth compact support generators of the native disc domain. -/
def roundDiscRawGenerators {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : ℂ → Submodule ℝ G) : Set (Raw(G)) :=
  {v | ∃ ξ : ℂ → G, ContDiffOn ℝ ∞ ξ closedDisc ∧ HasCompactSupport ξ ∧
    (∀ z ∈ discBoundary, ξ z ∈ P z) ∧ (v : ℂ → G × G × G) =ᵐ[μ] jet ξ}

theorem roundDiscRawGenerators_closure_span {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : ℂ → Submodule ℝ G) :
    (Submodule.span ℝ (roundDiscRawGenerators (p := p) P)).topologicalClosure =
      RealCompactDiscW1p (p := p) P := by
  unfold RealCompactDiscW1p SurfaceW1p
  congr 2
  ext v
  constructor
  · rintro ⟨ξ, hξ, hSupp, hB, h⟩
    exact ⟨ξ, hξ, hSupp, fun _ ↦ hB, h⟩
  · rintro ⟨ξ, hξ, hSupp, hB, h⟩
    exact ⟨ξ, hξ, hSupp, hB (), h⟩

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem roundDiscPair_hasCompactSupport {ξ : ℂ → E} {η : ℂ → F}
    (hξ : HasCompactSupport ξ) (hη : HasCompactSupport η) :
    HasCompactSupport (fun z ↦ (ξ z, η z)) := by
  apply (hξ.union hη).of_isClosed_subset isClosed_closure
  apply closure_minimal _ (hξ.isClosed.union hη.isClosed)
  intro z hz
  change (ξ z, η z) ≠ 0 at hz
  by_cases h : ξ z = 0
  · exact Or.inr (subset_closure (show z ∈ Function.support η from fun he ↦ hz (Prod.ext h he)))
  · exact Or.inl (subset_closure (show z ∈ Function.support ξ from h))

private theorem roundDiscProductJet (ξ : ℂ → E) (η : ℂ → F)
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc) (hη : ContDiffOn ℝ ∞ η closedDisc)
    (z : ℂ) (hz : z ∈ closedDisc) :
    roundDiscProductSlotEquiv (jet (fun w ↦ (ξ w, η w)) z) = (jet ξ z, jet η z) := by
  rw [roundDiscProductSlotEquiv_apply, compactDiscRawSlotMap_jet fstL (hξ.prodMk hη) hz,
    compactDiscRawSlotMap_jet sndL (hξ.prodMk hη) hz]
  rfl

/-- At the generating level the raw permutation is an exact product,
including the genuine compact support and moving boundary requirements. -/
theorem roundDiscProductRawGenerators_image (P : ℂ → Submodule ℝ E)
    (Q : ℂ → Submodule ℝ F) :
    roundDiscProductRawEquiv '' roundDiscRawGenerators (p := p) (fun z ↦ (P z).prod (Q z)) =
      roundDiscRawGenerators (p := p) P ×ˢ roundDiscRawGenerators (p := p) Q := by
  ext v
  constructor
  · rintro ⟨w, ⟨ξ, hξ, hSupp, hB, h⟩, rfl⟩
    refine ⟨⟨fstL ∘ ξ, (fstL).contDiff.comp_contDiffOn hξ, hSupp.comp_left (fstL).map_zero,
      fun z hz ↦ (Submodule.mem_prod.1 (hB z hz)).1, compactDiscRawSlotMapLp_represented fstL w hξ h⟩,
      ⟨sndL ∘ ξ, (sndL).contDiff.comp_contDiffOn hξ, hSupp.comp_left (sndL).map_zero,
        fun z hz ↦ (Submodule.mem_prod.1 (hB z hz)).2, compactDiscRawSlotMapLp_represented sndL w hξ h⟩⟩
  · rintro ⟨⟨ξ, hξ, hξs, hξb, hξv⟩, ⟨η, hη, hηs, hηb, hηv⟩⟩
    refine ⟨roundDiscProductRawEquiv.symm v,
      ⟨fun z ↦ (ξ z, η z), hξ.prodMk hη, roundDiscPair_hasCompactSupport hξs hηs,
        fun z hz ↦ Submodule.mem_prod.2 ⟨hξb z hz, hηb z hz⟩, ?_⟩,
      roundDiscProductRawEquiv.apply_symm_apply v⟩
    have hz : ∀ᵐ z ∂μ, z ∈ closedDisc := by
      unfold surfaceMeasure
      exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
    change roundDiscProductRawJoinL v =ᵐ[μ] jet (fun z ↦ (ξ z, η z))
    filter_upwards [roundDiscProductRawJoinL_ae v, hξv, hηv, hz] with z h hleft hright hclosed
    rw [h, hleft, hright, ← roundDiscProductJet ξ η hξ hη z hclosed,
      roundDiscProductSlotEquiv.symm_apply_apply]

private def roundDiscProductDomainSplitL (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F) :
    RealCompactDiscW1p (p := p) (fun z ↦ (P z).prod (Q z)) →L[ℝ]
      (RealCompactDiscW1p (p := p) P × RealCompactDiscW1p (p := p) Q) :=
  (realCompactDiscJetMapL fstL (fun _ _ _ hv ↦ (Submodule.mem_prod.1 hv).1)).prod
    (realCompactDiscJetMapL sndL (fun _ _ _ hv ↦ (Submodule.mem_prod.1 hv).2))

private def roundDiscProductDomainJoinL (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F) :
    (RealCompactDiscW1p (p := p) P × RealCompactDiscW1p (p := p) Q) →L[ℝ]
      RealCompactDiscW1p (p := p) (fun z ↦ (P z).prod (Q z)) :=
  (realCompactDiscJetMapL inlL (fun z _ _ hv ↦ Submodule.mem_prod.2 ⟨hv, (Q z).zero_mem⟩)).coprod
    (realCompactDiscJetMapL inrL (fun z _ _ hv ↦ Submodule.mem_prod.2 ⟨(P z).zero_mem, hv⟩))

private theorem roundDiscProductDomainSplitL_val (P : ℂ → Submodule ℝ E)
    (Q : ℂ → Submodule ℝ F) (x : RealCompactDiscW1p (p := p) (fun z ↦ (P z).prod (Q z))) :
    (((roundDiscProductDomainSplitL P Q x).1).val, ((roundDiscProductDomainSplitL P Q x).2).val) =
      roundDiscProductRawSplitL x.val := by
  apply Prod.ext
  · exact realCompactDiscJetMapL_val fstL (planes' := P) (fun _ _ _ hv ↦ (Submodule.mem_prod.1 hv).1) x
  · exact realCompactDiscJetMapL_val sndL (planes' := Q) (fun _ _ _ hv ↦ (Submodule.mem_prod.1 hv).2) x

private theorem roundDiscProductDomainJoinL_val (P : ℂ → Submodule ℝ E)
    (Q : ℂ → Submodule ℝ F) (x : RealCompactDiscW1p (p := p) P × RealCompactDiscW1p (p := p) Q) :
    (roundDiscProductDomainJoinL P Q x).val = roundDiscProductRawJoinL (x.1.val, x.2.val) := by
  unfold roundDiscProductDomainJoinL roundDiscProductRawJoinL
  rw [ContinuousLinearMap.coprod_apply, ContinuousLinearMap.coprod_apply]
  change (realCompactDiscJetMapL inlL _ x.1).val + (realCompactDiscJetMapL inrL _ x.2).val = _
  rw [realCompactDiscJetMapL_val, realCompactDiscJetMapL_val]

/-- The actual closed spans of the product raw generators are equivalent to
the product of the actual closed spans of the factor raw generators. -/
def roundDiscProductDomainEquiv (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F) :
    RealCompactDiscW1p (p := p) (fun z ↦ (P z).prod (Q z)) ≃L[ℝ]
      (RealCompactDiscW1p (p := p) P × RealCompactDiscW1p (p := p) Q) :=
  ContinuousLinearEquiv.equivOfInverse (roundDiscProductDomainSplitL P Q) (roundDiscProductDomainJoinL P Q)
    (by
      intro x
      apply Subtype.ext
      rw [roundDiscProductDomainJoinL_val, roundDiscProductDomainSplitL_val]
      exact roundDiscProductRawEquiv.symm_apply_apply x.val)
    (by
      intro x
      have h := roundDiscProductDomainSplitL_val P Q (roundDiscProductDomainJoinL P Q x)
      rw [roundDiscProductDomainJoinL_val] at h
      exact Prod.ext (Subtype.ext ((congrArg Prod.fst h).trans
        (congrArg Prod.fst (roundDiscProductRawEquiv.apply_symm_apply (x.1.val, x.2.val)))))
        (Subtype.ext ((congrArg Prod.snd h).trans
          (congrArg Prod.snd (roundDiscProductRawEquiv.apply_symm_apply (x.1.val, x.2.val))))))

theorem roundDiscProductDomainEquiv_val (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F)
    (x : RealCompactDiscW1p (p := p) (fun z ↦ (P z).prod (Q z))) :
    (((roundDiscProductDomainEquiv P Q x).1).val, ((roundDiscProductDomainEquiv P Q x).2).val) =
      roundDiscProductRawEquiv x.val :=
  roundDiscProductDomainSplitL_val P Q x

/-- The identity on actual completed closure carriers, in the original Lp
slots. No abstract product of Sobolev spaces is assumed. -/
theorem roundDiscProductRawClosure_image (P : ℂ → Submodule ℝ E) (Q : ℂ → Submodule ℝ F) :
    roundDiscProductRawEquiv ''
        (RealCompactDiscW1p (p := p) (fun z ↦ (P z).prod (Q z)) : Set (Raw(E × F))) =
      (RealCompactDiscW1p (p := p) P : Set (Raw(E))) ×ˢ
        (RealCompactDiscW1p (p := p) Q : Set (Raw(F))) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    let x := roundDiscProductDomainEquiv P Q ⟨w, hw⟩
    rw [← roundDiscProductDomainEquiv_val P Q ⟨w, hw⟩]
    exact ⟨x.1.property, x.2.property⟩
  · intro hv
    let x : RealCompactDiscW1p (p := p) P × RealCompactDiscW1p (p := p) Q :=
      (⟨v.1, hv.1⟩, ⟨v.2, hv.2⟩)
    let y := (roundDiscProductDomainEquiv P Q).symm x
    refine ⟨y.val, y.property, ?_⟩
    rw [← roundDiscProductDomainEquiv_val P Q y,
      show roundDiscProductDomainEquiv P Q y = x from (roundDiscProductDomainEquiv P Q).apply_symm_apply x]

end JainFirst.NativeInterface.V2
