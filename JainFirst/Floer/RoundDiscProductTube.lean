module

public import JainFirst.Floer.RoundDiscProductDomain
import all JainFirst.Floer.RoundDiscProductDomain
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.NativeInterface.V2.Tube

/-!
# Physical product of two native closed-disc tubes

The product tube is the literal pair of the factor tubes. It acts on the
same completed raw product carrier, with actual representative evaluation,
an open neighbourhood and a dense represented smooth core.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 3200000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation "D" => (Fin 0 → ℝ)
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P
local notation "fstL" => ContinuousLinearMap.fst ℝ E F
local notation "sndL" => ContinuousLinearMap.snd ℝ E F

variable {P : ℂ → Submodule ℝ E} {Q : ℂ → Submodule ℝ F}

local notation "R" => (fun z ↦ Submodule.prod (P z) (Q z))
local notation "G" => roundDiscProductDomainEquiv (p := p) P Q

/-- The actual closed-source value in the product native completion. -/
def roundDiscProductValue (a : W(P) →L[ℝ] C(closedDisc, E))
    (b : W(Q) →L[ℝ] C(closedDisc, F)) : W(R) →L[ℝ] C(closedDisc, E × F) :=
  ((ContinuousLinearMap.inl ℝ E F).compLeftContinuous ℝ closedDisc).comp
    (a.comp ((ContinuousLinearMap.fst ℝ W(P) W(Q)).comp (G).toContinuousLinearMap)) +
  ((ContinuousLinearMap.inr ℝ E F).compLeftContinuous ℝ closedDisc).comp
    (b.comp ((ContinuousLinearMap.snd ℝ W(P) W(Q)).comp (G).toContinuousLinearMap))

@[simp] theorem roundDiscProductValue_apply (a : W(P) →L[ℝ] C(closedDisc, E))
    (b : W(Q) →L[ℝ] C(closedDisc, F)) (x : W(R)) (z : closedDisc) :
    roundDiscProductValue a b x z = (a (G x).1 z, b (G x).2 z) := by
  change (a (G x).1 z, (0 : F)) + ((0 : E), b (G x).2 z) = _
  simp

private theorem roundDiscProduct_represented_factors (x : W(R)) {ξ : ℂ → E × F}
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (x.val : ℂ → (E × F) × (E × F) × (E × F)) =ᵐ[μ] jet ξ) :
    ((G x).1.val : ℂ → E × E × E) =ᵐ[μ] jet (fstL ∘ ξ) ∧
      ((G x).2.val : ℂ → F × F × F) =ᵐ[μ] jet (sndL ∘ ξ) := by
  have ha : (G x).1.val = compactDiscRawSlotMapLp fstL x.val :=
    congrArg Prod.fst (roundDiscProductDomainEquiv_val P Q x)
  have hb : (G x).2.val = compactDiscRawSlotMapLp sndL x.val :=
    congrArg Prod.snd (roundDiscProductDomainEquiv_val P Q x)
  rw [ha, hb]
  exact ⟨compactDiscRawSlotMapLp_represented fstL x.val hξ hraw,
    compactDiscRawSlotMapLp_represented sndL x.val hξ hraw⟩

/-- The product native coordinate is represented by a smooth raw jet
exactly when the two actual factor coordinates admit such representatives. -/
theorem roundDiscProduct_represented_iff (x : W(R)) :
    (∃ ξ : ℂ → E × F, ContDiffOn ℝ ∞ ξ closedDisc ∧
      (x.val : ℂ → (E × F) × (E × F) × (E × F)) =ᵐ[μ] jet ξ) ↔
    (∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ closedDisc ∧
      ((G x).1.val : ℂ → E × E × E) =ᵐ[μ] jet ξ) ∧
    (∃ ξ : ℂ → F, ContDiffOn ℝ ∞ ξ closedDisc ∧
      ((G x).2.val : ℂ → F × F × F) =ᵐ[μ] jet ξ) := by
  constructor
  · rintro ⟨ξ, hξ, hraw⟩
    have h := roundDiscProduct_represented_factors x hξ hraw
    exact ⟨⟨fstL ∘ ξ, (fstL).contDiff.comp_contDiffOn hξ, h.1⟩,
      ⟨sndL ∘ ξ, (sndL).contDiff.comp_contDiffOn hξ, h.2⟩⟩
  · rintro ⟨⟨ξ, hξ, hrawξ⟩, ⟨η, hη, hrawη⟩⟩
    refine ⟨fun z ↦ (ξ z, η z), hξ.prodMk hη, ?_⟩
    let v := ((G x).1.val, (G x).2.val)
    have hx : roundDiscProductRawEquiv.symm v = x.val := by
      rw [show v = roundDiscProductRawEquiv x.val from roundDiscProductDomainEquiv_val P Q x,
        ContinuousLinearEquiv.symm_apply_apply]
    have hz : ∀ᵐ z ∂μ, z ∈ closedDisc := by
      unfold surfaceMeasure
      exact (ae_restrict_mem isOpen_ball.measurableSet).mono fun _ hz ↦ ball_subset_closedBall hz
    rw [← hx]
    change roundDiscProductRawJoinL v =ᵐ[μ] jet (fun z ↦ (ξ z, η z))
    filter_upwards [roundDiscProductRawJoinL_ae v, hrawξ, hrawη, hz] with z h hleft hright hclosed
    rw [h, show v.1 z = jet ξ z from hleft, show v.2 z = jet η z from hright,
      ← roundDiscProductJet ξ η hξ hη z hclosed, roundDiscProductSlotEquiv.symm_apply_apply]

variable {H H' M N : Type} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [MetricSpace M] [ChartedSpace H M]
  [MetricSpace N] [ChartedSpace H' N]

/-- The literal product of two finite physical tubes at the same source point. -/
def roundDiscProductTube (a : D × ℂ × E → M) (b : D × ℂ × F → N) : D × ℂ × (E × F) → M × N :=
  fun z ↦ (a (z.1, z.2.1, z.2.2.1), b (z.1, z.2.1, z.2.2.2))

/-- The physical product map on the same completed native coordinates. -/
def roundDiscProductMap (a : W(P) → ℂ → M) (b : W(Q) → ℂ → N) : W(R) → ℂ → M × N :=
  fun x z ↦ (a (G x).1 z, b (G x).2 z)

/-- Every pair of literal native tubes gives a literal tube in their
actual raw product domain. Factor witnesses are used unchanged and the
new finite tube is precisely their pointwise product. -/
theorem exists_roundDiscProduct_tubularRealization
    {Ua Ca : Set W(P)} {Ub Cb : Set W(Q)}
    (hUa : IsOpen Ua) (hUb : IsOpen Ub) (ha0 : 0 ∈ Ca) (hb0 : 0 ∈ Cb)
    (haC : Ca ⊆ Ua) (hbC : Cb ⊆ Ub) (haD : Ua ⊆ closure Ca) (hbD : Ub ⊆ closure Cb)
    {ma : W(P) → ℂ → M} {mb : W(Q) → ℂ → N}
    (ha : TubularChartRealization (I := I) closedDisc μ p jet (ContinuousLinearMap.id ℝ _)
      (W(P)).subtypeL (fun _ ↦ (0 : D)) Ua Ca ma)
    (hb : TubularChartRealization (I := J) closedDisc μ p jet (ContinuousLinearMap.id ℝ _)
      (W(Q)).subtypeL (fun _ ↦ (0 : D)) Ub Cb mb) :
    ∃ U core : Set W(R), IsOpen U ∧ 0 ∈ core ∧ core ⊆ U ∧ U ⊆ closure core ∧
      U ⊆ G ⁻¹' (Ua ×ˢ Ub) ∧ core ⊆ G ⁻¹' (Ca ×ˢ Cb) ∧
      TubularChartRealization (I := I.prod J) closedDisc μ p jet (ContinuousLinearMap.id ℝ _)
        (W(R)).subtypeL (fun _ ↦ (0 : D)) U core (roundDiscProductMap ma mb) := by
  obtain ⟨va, ta, ra, hra, hraV, hraC, hta, haMap, haInj⟩ := ha
  obtain ⟨vb, tb, rb, hrb, hrbV, hrbC, htb, hbMap, hbInj⟩ := hb
  let r := min ra rb
  have hr : 0 < r := lt_min hra hrb
  have hral : r ≤ ra := min_le_left _ _
  have hrbl : r ≤ rb := min_le_right _ _
  let U := G ⁻¹' ((Ua ∩ va ⁻¹' ball 0 r) ×ˢ (Ub ∩ vb ⁻¹' ball 0 r))
  let core := U ∩ G ⁻¹' (Ca ×ˢ Cb)
  have hU : IsOpen U := ((hUa.inter (isOpen_ball.preimage va.continuous)).prod
    (hUb.inter (isOpen_ball.preimage vb.continuous))).preimage (G).continuous
  have h0 : 0 ∈ core := by
    change G 0 ∈ (Ua ∩ va ⁻¹' ball 0 r) ×ˢ (Ub ∩ vb ⁻¹' ball 0 r) ∩ (Ca ×ˢ Cb)
    rw [(G).map_zero]
    change ⟨(0 : W(P)), (0 : W(Q))⟩ ∈ (Ua ∩ va ⁻¹' ball 0 r) ×ˢ (Ub ∩ vb ⁻¹' ball 0 r) ∩ (Ca ×ˢ Cb)
    refine ⟨⟨⟨haC ha0, ?_⟩, ⟨hbC hb0, ?_⟩⟩, ⟨ha0, hb0⟩⟩
    · change va 0 ∈ ball 0 r
      rw [va.map_zero]
      exact mem_ball_self hr
    · change vb 0 ∈ ball 0 r
      rw [vb.map_zero]
      exact mem_ball_self hr
  have hUold : U ⊆ G ⁻¹' (Ua ×ˢ Ub) := fun _ hx ↦ ⟨hx.1.1, hx.2.1⟩
  have hd : U ⊆ closure core := by
    intro x hx
    apply hU.inter_closure
    refine ⟨hx, (G).toHomeomorph.isOpenMap.preimage_closure_subset_closure_preimage ?_⟩
    change G x ∈ closure (Ca ×ˢ Cb)
    rw [closure_prod_eq]
    exact ⟨haD (hUold hx).1, hbD (hUold hx).2⟩
  refine ⟨U, core, hU, h0, inter_subset_left, hd, hUold, inter_subset_right,
    roundDiscProductValue va vb, roundDiscProductTube ta tb, r, hr, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ x hξ hraw z
    rw [roundDiscProductValue_apply]
    have h := roundDiscProduct_represented_factors x hξ hraw
    exact Prod.ext
      (hraV (fstL ∘ ξ) (G x).1 ((fstL).contDiff.comp_contDiffOn hξ) h.1 z)
      (hrbV (sndL ∘ ξ) (G x).2 ((sndL).contDiff.comp_contDiffOn hξ) h.2 z)
  · intro x hx
    exact (roundDiscProduct_represented_iff x).2 ⟨hraC _ hx.2.1, hrbC _ hx.2.2⟩
  · have hsA : ContDiff ℝ ∞ (fun z : D × ℂ × (E × F) ↦ (z.1, z.2.1, z.2.2.1)) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.fst)
    have hsB : ContDiff ℝ ∞ (fun z : D × ℂ × (E × F) ↦ (z.1, z.2.1, z.2.2.2)) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd.snd)
    refine (hta.comp hsA.contMDiff.contMDiffOn ?_).prodMk (htb.comp hsB.contMDiff.contMDiffOn ?_)
    · rintro z ⟨⟨x, hx, hp⟩, hz, hv⟩
      exact ⟨⟨(G x).1, (hUold hx).1, hp⟩, hz, ((norm_fst_le z.2.2).trans_lt hv).trans_le hral⟩
    · rintro z ⟨⟨x, hx, hp⟩, hz, hv⟩
      exact ⟨⟨(G x).2, (hUold hx).2, hp⟩, hz, ((norm_snd_le z.2.2).trans_lt hv).trans_le hrbl⟩
  · intro x hx z
    change ‖roundDiscProductValue va vb x z‖ < r ∧
      roundDiscProductMap ma mb x z = roundDiscProductTube ta tb (0, z, roundDiscProductValue va vb x z)
    rw [roundDiscProductValue_apply]
    exact ⟨max_lt ((ContinuousMap.norm_coe_le_norm _ z).trans_lt (mem_ball_zero_iff.1 hx.1.2))
        ((ContinuousMap.norm_coe_le_norm _ z).trans_lt (mem_ball_zero_iff.1 hx.2.2)),
      Prod.ext (haMap _ (hUold hx).1 z).2 (hbMap _ (hUold hx).2 z).2⟩
  · intro x hx z hz v hv w hw he
    apply Prod.ext
    · apply haInj _ (hUold hx).1 z hz _ _ (congrArg Prod.fst he)
      · exact mem_ball_zero_iff.2 (((norm_fst_le v).trans_lt (mem_ball_zero_iff.1 hv)).trans_le hral)
      · exact mem_ball_zero_iff.2 (((norm_fst_le w).trans_lt (mem_ball_zero_iff.1 hw)).trans_le hral)
    · apply hbInj _ (hUold hx).2 z hz _ _ (congrArg Prod.snd he)
      · exact mem_ball_zero_iff.2 (((norm_snd_le v).trans_lt (mem_ball_zero_iff.1 hv)).trans_le hrbl)
      · exact mem_ball_zero_iff.2 (((norm_snd_le w).trans_lt (mem_ball_zero_iff.1 hw)).trans_le hrbl)

end JainFirst.NativeInterface.V2
