module

public import JainFirst.StripRegularPoints
import all JainFirst.StripRegularPoints
import all JainFirst.StripRegularitySlice
import all JainFirst.StripRegularityContinuation

/-!
# Comparison of two Floer strips on equal time slices

The local comparison argument of Floer--Hofer--Salamon, Lemma 4.2, applies to
two solutions. A compact-image Baire argument chooses a continuous matching
branch. The equation makes this branch a translation, and unique continuation
extends the resulting equality to the entire connected strip.

The statements concern explicit finite-dimensional vector-space Floer
equations. Applying them to manifold-valued strips requires an ambient or
coordinate realization and the reversal covariance of the equation. Generic
regularity also requires the corresponding parameter-family argument.
-/

public noncomputable section

open Filter Function Metric Set Topology TauCeti

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "Point" => (ℝ × ℝ)

section Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] {u v : Point → X}

/-- A compact injective partner chart gives a continuous same-time matching
branch for two different maps. -/
theorem exists_continuousOn_twoMap_slice_eq_of_injOn
    {O K W : Set Point} (hu : ContinuousOn u O) (hv : ContinuousOn v O)
    (hK : IsCompact K) (hKO : K ⊆ O)
    (hinj : InjOn (fun z ↦ (v z, z.2)) K) (hWO : W ⊆ O) (hWne : W.Nonempty)
    (h : ∀ z ∈ W, ∃ q ∈ K, (v q, q.2) = (u z, z.2)) :
    ∃ φ : Point → ℝ, ContinuousOn φ W ∧
      ∀ z ∈ W, (φ z, z.2) ∈ K ∧ v (φ z, z.2) = u z := by
  have hKne : K.Nonempty := by
    obtain ⟨z, hz⟩ := hWne
    obtain ⟨q, hq, _⟩ := h z hz
    exact ⟨q, hq⟩
  let _ : Nonempty K := hKne.to_subtype
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K → X × ℝ := fun q ↦ (v q, (q : Point).2)
  have hF : Continuous F :=
    ((hv.mono hKO).prodMk continuousOn_snd).domRestrict
  have hFi : Injective F := fun a b hab ↦ Subtype.ext (hinj a.property b.property hab)
  have hw : ∀ z ∈ W, ∃ q : K, F q = (u z, z.2) := by
    intro z hz
    obtain ⟨q, hq, heq⟩ := h z hz
    exact ⟨⟨q, hq⟩, heq⟩
  choose! w hw using hw
  have hwc : ContinuousOn w W := (hF.isClosedEmbedding hFi).isEmbedding.continuousOn_iff.mpr
    (((hu.prodMk continuousOn_snd).mono hWO).congr fun z hz ↦ hw z hz)
  refine ⟨fun z ↦ (w z : Point).1, (continuous_subtype_val.comp_continuousOn hwc).fst,
    fun z hz ↦ ?_⟩
  have ht := congrArg Prod.snd (hw z hz)
  have hp : ((w z : Point).1, z.2) = (w z : Point) := Prod.ext rfl ht.symm
  rw [hp]
  exact ⟨(w z).property, congrArg Prod.fst (hw z hz)⟩

/-- If one map has a same-time partner under a second map throughout an open
set, a noncritical partner can be chosen continuously on a smaller open set.
Only countably many exceptional partner points are permitted. -/
theorem exists_continuousOn_twoMap_slice_eq
    {O G U : Set Point} (hu : ContinuousOn u O) (hv : ContinuousOn v O)
    (hO : IsOpen O) (hG : IsOpen G) (hGO : G ⊆ O)
    (hGinj : ∀ p ∈ G, ∃ N ∈ 𝓝 p, InjOn (fun z ↦ (v z, z.2)) N)
    (hGc : (O \ G).Countable) (hU : IsOpen U) (hUO : U ⊆ O) (hUne : U.Nonempty)
    (h : ∀ z ∈ U, ∃ s, (s, z.2) ∈ O ∧ v (s, z.2) = u z) :
    ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧ ∃ φ : Point → ℝ,
      ContinuousOn φ W ∧ ∀ z ∈ W, v (φ z, z.2) = u z ∧ (φ z, z.2) ∈ G := by
  obtain ⟨T, hTc, r, hGT, hrG, hrinj⟩ :=
    exists_countable_closedBall_cover_injOn hG hGinj
  have := hTc.to_subtype
  have := hGc.to_subtype
  let f : T ⊕ (O \ G : Set Point) → Set Point
    | .inl p => Oᶜ ∪ (fun z ↦ (u z, z.2)) ⁻¹'
        ((fun z ↦ (v z, z.2)) '' closedBall (p : Point) (r p))
    | .inr q => Prod.snd ⁻¹' {(q : Point).2}
  have hf (i) : IsClosed (f i) := by
    rcases i with p | q
    · have hK := (isCompact_closedBall (p : Point) (r p)).image_of_continuousOn
        ((hv.mono ((hrG p p.property).trans hGO)).prodMk continuousOn_snd)
      have ho := (hu.prodMk continuousOn_snd).isOpen_inter_preimage hO hK.isClosed.isOpen_compl
      apply isOpen_compl_iff.mp
      simpa only [f, compl_union, compl_compl, ← preimage_compl] using ho
    · exact isClosed_singleton.preimage continuous_snd
  have hcover : U ⊆ ⋃ i, f i := by
    intro z hz
    obtain ⟨s, hsO, hsu⟩ := h z hz
    apply mem_iUnion.mpr
    by_cases hsG : (s, z.2) ∈ G
    · obtain ⟨p, hp, hps⟩ := mem_iUnion₂.mp (hGT hsG)
      exact ⟨.inl ⟨p, hp⟩, Or.inr ⟨(s, z.2), hps, Prod.ext hsu rfl⟩⟩
    · exact ⟨.inr ⟨(s, z.2), hsO, hsG⟩, rfl⟩
  obtain ⟨i, hWi⟩ := exists_inter_interior_nonempty_of_subset_iUnion hU hUne hf hcover
  rcases i with p | q
  · let W := U ∩ interior (f (.inl p))
    have hWO : W ⊆ O := inter_subset_left.trans hUO
    obtain ⟨φ, hφc, hφ⟩ := exists_continuousOn_twoMap_slice_eq_of_injOn hu hv
      (isCompact_closedBall (p : Point) (r p)) ((hrG p p.property).trans hGO)
      (hrinj p p.property) hWO hWi (fun z hz ↦ by
        exact (interior_subset hz.2).resolve_left (not_not.mpr (hWO hz)))
    exact ⟨W, inter_subset_left, hU.inter isOpen_interior, hWi, φ, hφc,
      fun z hz ↦ ⟨(hφ z hz).2, hrG p p.property (hφ z hz).1⟩⟩
  · obtain ⟨z, _, hz⟩ := hWi
    exact False.elim (by simp only [f, interior_horizontalLine, notMem_empty] at hz)

end Topology

section Equation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {u v : Point → V}

/-- The derivative of a continuous same-time matching branch for two maps. -/
theorem exists_hasFDerivAt_of_eventually_twoMap_slice_eq {φ : Point → ℝ} {z : Point}
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (φ z, z.2))
    (hφ : ContinuousAt φ z) (heq : ∀ᶠ w in 𝓝 z, v (φ w, w.2) = u w)
    (hd : fderiv ℝ v (φ z, z.2) stdComplexLineReal ≠ 0) :
    ∃ φ' : Point →L[ℝ] ℝ, HasFDerivAt φ φ' z ∧
      fderiv ℝ v (φ z, z.2) ∘L φ'.prod (ContinuousLinearMap.snd ℝ ℝ ℝ) = fderiv ℝ u z := by
  obtain ⟨π, hπ⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (injective_prod_snd_of_apply_ne_zero hd)
  have hg : HasFDerivAt (fun w ↦ (φ w, w.2))
      (π ∘L (fderiv ℝ u z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    HasFDerivAt.of_comp_of_leftInverse (f := fun q : Point ↦ (v q, q.2))
      (hφ.prodMk continuousAt_snd) (hv.hasFDerivAt.prodMk hasFDerivAt_snd)
      (hu.hasFDerivAt.prodMk hasFDerivAt_snd) (heq.mono fun w hw ↦ by simp [hw]) hπ
  have hφ' := hasFDerivAt_fst.comp z hg
  exact ⟨_, hφ', ((hv.hasFDerivAt.comp z (hφ'.prodMk hasFDerivAt_snd)).congr_of_eventuallyEq
    (heq.mono fun w hw ↦ hw.symm)).unique hu.hasFDerivAt⟩

/-- Two solutions of the same time-dependent Floer equation can match along
a continuous noncritical same-time branch only with translation derivative. -/
theorem hasFDerivAt_fst_of_twoMap_floerOperator_eq_zero {ω : SymplecticForm V}
    {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ} {φ : Point → ℝ} {z : Point}
    (hJJ : J z.2 (u z) ∘L J z.2 (u z) = -ContinuousLinearMap.id ℝ V)
    (hu : DifferentiableAt ℝ u z) (hv : DifferentiableAt ℝ v (φ z, z.2))
    (hFu : ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hFv : ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v (φ z, z.2) = 0)
    (hφ : ContinuousAt φ z) (heq : ∀ᶠ w in 𝓝 z, v (φ w, w.2) = u w)
    (hd : fderiv ℝ v (φ z, z.2) stdComplexLineReal ≠ 0) :
    HasFDerivAt φ (ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
  obtain ⟨φ', hφ', hL⟩ := exists_hasFDerivAt_of_eventually_twoMap_slice_eq hu hv hφ heq hd
  set L := fderiv ℝ v (φ z, z.2)
  set a := L stdComplexLineReal
  set l := φ' stdComplexLineReal
  set m := φ' stdComplexLineImag
  have hb : fderiv ℝ u z stdComplexLineReal = l • a := by
    rw [← hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ← map_smul]
    congr 1
    simp [l, stdComplexLineReal_eq]
  have hc : fderiv ℝ u z stdComplexLineImag = m • a + L stdComplexLineImag := by
    rw [← hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [m, stdComplexLineReal_eq, stdComplexLineImag_eq]
  let Jc : AlmostComplexStructure V :=
    ⟨(J z.2 (u z) : V →ₗ[ℝ] V), LinearMap.ext fun w ↦ by simpa using congr($hJJ w)⟩
  have hJc (w : V) : Jc w = J z.2 (u z) w := rfl
  have hkey : (l - 1) • a + m • Jc a = 0 := by
    rw [SymplecticForm.floerOperator_def] at hFu hFv
    simp only [heq.self_of_nhds] at hFv
    have h := congr($hFu - $hFv)
    rw [hb, hc, sub_zero] at h
    rw [hJc, ← map_smul (J z.2 (u z)) m a]
    calc (l - 1) • a + J z.2 (u z) (m • a)
        = l • a - ω.hamiltonianVectorField (fun _ ↦ 0) (u z) +
            J z.2 (u z) (m • a + L stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (u z)) -
          (a - ω.hamiltonianVectorField (fun _ ↦ 0) (u z) +
            J z.2 (u z) (L stdComplexLineImag - ω.hamiltonianVectorField (H z.2) (u z))) := by
          simp only [map_sub, map_add, sub_smul, one_smul]
          abel
      _ = 0 := h
  obtain ⟨hl, hm⟩ := LinearIndependent.pair_iff.mp (Jc.linearIndependent_pair hd) _ _ hkey
  convert hφ' using 1
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hw : w = w.1 • stdComplexLineReal + w.2 • stdComplexLineImag := by
    ext <;> simp [stdComplexLineReal_eq, stdComplexLineImag_eq]
  have hl' : φ' stdComplexLineReal = 1 := sub_eq_zero.mp hl
  have hm' : φ' stdComplexLineImag = 0 := hm
  rw [hw]
  simp only [map_add, map_smul, hl', hm']
  simp [stdComplexLineReal_eq, stdComplexLineImag_eq]

/-- A continuous noncritical same-time matching branch for two Floer
solutions is a translation on a neighborhood of each point. -/
theorem exists_eventually_eq_add_of_twoMap_floerOperator_eq_zero
    {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V} {H : ℝ → V → ℝ}
    {φ : Point → ℝ} {T : Set ℝ} {W : Set Point}
    (hJJ : ∀ z ∈ univ ×ˢ T, J z.2 (u z) ∘L J z.2 (u z) = -ContinuousLinearMap.id ℝ V)
    (hu : ∀ z ∈ univ ×ˢ T, DifferentiableAt ℝ u z)
    (hv : ∀ z ∈ univ ×ˢ T, DifferentiableAt ℝ v z)
    (hFu : ∀ z ∈ univ ×ˢ T,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hFv : ∀ z ∈ univ ×ˢ T,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    (hW : IsOpen W) (hWT : W ⊆ univ ×ˢ T) (hφc : ContinuousOn φ W)
    (hφv : ∀ z ∈ W, v (φ z, z.2) = u z)
    (hφd : ∀ z ∈ W, fderiv ℝ v (φ z, z.2) stdComplexLineReal ≠ 0)
    {z₀ : Point} (hz₀ : z₀ ∈ W) :
    ∃ c, ∀ᶠ z in 𝓝 z₀, φ z = z.1 + c := by
  have hd z (hz : z ∈ W) : HasFDerivAt (fun w ↦ φ w - w.1) (0 : Point →L[ℝ] ℝ) z := by
    have hφz : (φ z, z.2) ∈ univ ×ˢ T := ⟨mem_univ _, (hWT hz).2⟩
    have h := (hasFDerivAt_fst_of_twoMap_floerOperator_eq_zero (hJJ z (hWT hz))
      (hu z (hWT hz)) (hv _ hφz) (hFu z (hWT hz)) (hFv _ hφz)
      ((hφc z hz).continuousAt (hW.mem_nhds hz))
      (eventually_of_mem (hW.mem_nhds hz) hφv) (hφd z hz)).sub hasFDerivAt_fst
    rwa [sub_self] at h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW z₀ hz₀
  refine ⟨φ z₀ - z₀.1, eventually_of_mem (ball_mem_nhds z₀ hε) fun z hz ↦ ?_⟩
  have h := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball z₀ ε).isPreconnected
    (fun w hw ↦ (hd w (hball hw)).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hd w (hball hw)).fderiv) hz (mem_ball_self hε)
  linarith

variable {ω : SymplecticForm V} {J : ℝ → V → V →L[ℝ] V}
  {H : ℝ → V → ℝ} {T : Set ℝ}

/-- If two solutions share all same-time values on a nonempty open region,
and the second is nonstationary, they are translates on the whole connected
band. No asymptotic or boundary assumption is needed. -/
theorem exists_eqOn_translate_of_twoMap_slice_containment
    (hT : IsOpen T) (hTc : IsPreconnected T)
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ J p.1 p.2))
    (hJJu : ∀ z ∈ univ ×ˢ T, J z.2 (u z) ∘L J z.2 (u z) = -ContinuousLinearMap.id ℝ V)
    (hJJv : ∀ z ∈ univ ×ˢ T, J z.2 (v z) ∘L J z.2 (v z) = -ContinuousLinearMap.id ℝ V)
    (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ T)) (hv : ContDiffOn ℝ 2 v (univ ×ˢ T))
    (hFu : ∀ z ∈ univ ×ˢ T,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hFv : ∀ z ∈ univ ×ˢ T,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    (hne : ∃ z ∈ univ ×ˢ T, fderiv ℝ v z stdComplexLineReal ≠ 0)
    {U : Set Point} (hU : IsOpen U) (hUT : U ⊆ univ ×ˢ T) (hUne : U.Nonempty)
    (hcover : ∀ z ∈ U, ∃ s, v (s, z.2) = u z) :
    ∃ c : ℝ, EqOn u (fun z ↦ v (z + (c, 0))) (univ ×ˢ T) := by
  have hB : IsOpen (univ ×ˢ T : Set Point) := isOpen_univ.prod hT
  have hBc : IsPreconnected (univ ×ˢ T : Set Point) := isPreconnected_univ.prod hTc
  have hu1 : ContDiffOn ℝ 1 u (univ ×ˢ T) := hu.of_le one_le_two
  have hv1 : ContDiffOn ℝ 1 v (univ ×ˢ T) := hv.of_le one_le_two
  have hG := isOpen_univ_prod_inter_setOf_fderiv_apply_ne_zero hT hv1
  have hinv {A : Type _} (f : ℝ → A) (z : Point) (_ : z ∈ univ ×ˢ T) :
      ∀ᶠ c : ℝ in 𝓝 0, (fun p : Point ↦ f p.2) (z + c • stdComplexLineReal) = f z.2 :=
    Eventually.of_forall fun c ↦ by simp [stdComplexLineReal_eq]
  have hJ' : ContDiff ℝ 1 (fun p : Point × V ↦ J p.1.2 p.2) :=
    hJ.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hH' : ContDiff ℝ 2 (uncurry fun p : Point ↦ H p.2) :=
    hH.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  have hK₀ : ContDiff ℝ 2 (uncurry fun (_ : Point) (_ : V) ↦ (0 : ℝ)) := contDiff_const
  have hGc : (univ ×ˢ T \ (univ ×ˢ T ∩ {z | fderiv ℝ v z stdComplexLineReal ≠ 0})).Countable := by
    refine (countable_inter_setOf_fderiv_apply_eq_zero_of_floerOperator_eq_zero hB hBc
      (hinv J) (hinv fun (_ : ℝ) (_ : V) ↦ (0 : ℝ)) (hinv H) (fun _ _ ↦ hJ'.contDiffAt)
      hJJv (fun _ _ ↦ hK₀.contDiffAt) (fun _ _ ↦ hH'.contDiffAt) hv hFv hne).mono ?_
    intro z hz
    exact ⟨hz.1, not_not.mp fun h ↦ hz.2 ⟨hz.1, h⟩⟩
  obtain ⟨W, hWU, hWo, ⟨z₀, hz₀⟩, φ, hφc, hφ⟩ :=
    exists_continuousOn_twoMap_slice_eq hu.continuousOn hv.continuousOn hB hG inter_subset_left
      (fun p hp ↦ exists_mem_nhds_injOn_of_fderiv_apply_ne_zero
        (hv1.contDiffAt (hB.mem_nhds hp.1)) hp.2) hGc hU hUT hUne
      (fun z hz ↦ by
        obtain ⟨s, hs⟩ := hcover z hz
        exact ⟨s, ⟨mem_univ _, (hUT hz).2⟩, hs⟩)
  have hWT := hWU.trans hUT
  obtain ⟨c, hc⟩ := exists_eventually_eq_add_of_twoMap_floerOperator_eq_zero hJJu
    (fun z hz ↦ (hu1.contDiffAt (hB.mem_nhds hz)).differentiableAt one_ne_zero)
    (fun z hz ↦ (hv1.contDiffAt (hB.mem_nhds hz)).differentiableAt one_ne_zero)
    hFu hFv hWo hWT hφc (fun z hz ↦ (hφ z hz).1) (fun z hz ↦ (hφ z hz).2.2) hz₀
  obtain ⟨N, hN, hNo, hzN⟩ := _root_.mem_nhds_iff.mp (inter_mem hc (hWo.mem_nhds hz₀))
  have hFvc z (hz : z ∈ univ ×ˢ T) :
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2)
        (fun z ↦ v (z + (c, 0))) z = 0 := by
    have h := ω.floerOperator_comp_sub J H v (-c) z
    have he : (fun w ↦ v (w - (-c, 0))) = fun w ↦ v (w + (c, 0)) := by
      ext w
      rw [sub_eq_add_neg, Prod.neg_mk, neg_neg, neg_zero]
    rw [he] at h
    rw [h]
    exact hFv _ ⟨mem_univ _, by simpa using hz.2⟩
  refine ⟨c, eqOn_of_floerOperator_eq_zero_of_eqOn hB hBc (fun _ _ ↦ hJ'.contDiffAt)
    hJJu (fun _ _ ↦ hK₀.contDiffAt) (fun _ _ ↦ hH'.contDiffAt) hu1
    (hv1.comp (contDiff_id.add contDiff_const).contDiffOn
      (fun z hz ↦ ⟨mem_univ _, by simpa using hz.2⟩)) hFu hFvc hNo ⟨z₀, hzN⟩
    (fun z hz ↦ hWT (hN hz).2) ?_⟩
  intro z hz
  exact (hφ z (hN hz).2).1.symm.trans
    (congrArg v (Prod.ext (hN hz).1 (add_zero _).symm))

/-- Unless two solutions, the second nonstationary, are translates, points of the first
whose time slice misses the entire second solution are dense in the band. -/
theorem subset_closure_no_twoMap_slice_partner
    (hT : IsOpen T) (hTc : IsPreconnected T)
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ J p.1 p.2))
    (hJJu : ∀ z ∈ univ ×ˢ T, J z.2 (u z) ∘L J z.2 (u z) = -ContinuousLinearMap.id ℝ V)
    (hJJv : ∀ z ∈ univ ×ˢ T, J z.2 (v z) ∘L J z.2 (v z) = -ContinuousLinearMap.id ℝ V)
    (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ T)) (hv : ContDiffOn ℝ 2 v (univ ×ˢ T))
    (hFu : ∀ z ∈ univ ×ˢ T,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hFv : ∀ z ∈ univ ×ˢ T,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    (hne : ∃ z ∈ univ ×ˢ T, fderiv ℝ v z stdComplexLineReal ≠ 0)
    (hnot : ∀ c : ℝ, ¬ EqOn u (fun z ↦ v (z + (c, 0))) (univ ×ˢ T)) :
    univ ×ˢ T ⊆ closure ((univ ×ˢ T) ∩ {z | ∀ s, v (s, z.2) ≠ u z}) := by
  intro z hz
  refine mem_closure_iff.mpr fun U hU hzU ↦ not_not.mp fun hn ↦ ?_
  obtain ⟨c, hc⟩ := exists_eqOn_translate_of_twoMap_slice_containment hT hTc hJ hJJu hJJv
    hH hu hv hFu hFv hne (hU.inter (isOpen_univ.prod hT)) inter_subset_right
    ⟨z, hzU, hz⟩ (fun w hw ↦ by
      by_contra! h
      exact hn ⟨w, hw.1, hw.2, h⟩)
  exact hnot c hc

/-- A free reversal cannot fix any entire strip up to translation. Freeness
is only required along the image of the strip. -/
theorem not_eqOn_free_reversal_translate {X : Type*} {u : Point → X} {ρ : X → X}
    {T : Set ℝ} (hT : T.Nonempty) (hfree : ∀ z ∈ univ ×ˢ T, ρ (u z) ≠ u z) (c : ℝ) :
    ¬ EqOn u (fun z ↦ ρ (u (-(z.1 + c), z.2))) (univ ×ˢ T) := by
  obtain ⟨t, ht⟩ := hT
  intro h
  have he := h (show (-c / 2, t) ∈ univ ×ˢ T from ⟨mem_univ _, ht⟩)
  have hs : -(-c / 2 + c) = -c / 2 := by ring
  exact hfree (-c / 2, t) ⟨mem_univ _, ht⟩ (by simpa only [hs] using he.symm)

/-- If reversing and applying a fixed-point-free target map produces another
solution, points with no same-time partner under that target map are dense.
The solution and regularity hypotheses concern the actual two maps. -/
theorem subset_closure_no_free_reversal_partner
    (hT : IsOpen T) (hTc : IsPreconnected T)
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ J p.1 p.2))
    (hJJu : ∀ z ∈ univ ×ˢ T, J z.2 (u z) ∘L J z.2 (u z) = -ContinuousLinearMap.id ℝ V)
    (hJJv : ∀ z ∈ univ ×ˢ T, J z.2 (v z) ∘L J z.2 (v z) = -ContinuousLinearMap.id ℝ V)
    (hH : ContDiff ℝ 2 (uncurry H))
    (hu : ContDiffOn ℝ 2 u (univ ×ˢ T)) (hv : ContDiffOn ℝ 2 v (univ ×ˢ T))
    (hFu : ∀ z ∈ univ ×ˢ T,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) u z = 0)
    (hFv : ∀ z ∈ univ ×ˢ T,
      ω.floerOperator (fun p ↦ J p.2) (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    (hne : ∃ z ∈ univ ×ˢ T, fderiv ℝ v z stdComplexLineReal ≠ 0)
    (ρ : V → V) (hreversal : ∀ s t, v (s, t) = ρ (u (-s, t)))
    (hfree : ∀ z ∈ univ ×ˢ T, ρ (u z) ≠ u z) :
    univ ×ˢ T ⊆ closure ((univ ×ˢ T) ∩ {z | ∀ s, ρ (u (s, z.2)) ≠ u z}) := by
  have hTne : T.Nonempty := by
    obtain ⟨z, hz, _⟩ := hne
    exact ⟨z.2, hz.2⟩
  have hnot (c : ℝ) : ¬ EqOn u (fun z ↦ v (z + (c, 0))) (univ ×ˢ T) := by
    intro h
    apply not_eqOn_free_reversal_translate hTne hfree c
    intro z hz
    simpa only [Prod.fst_add, Prod.snd_add, add_zero, hreversal] using h hz
  refine (subset_closure_no_twoMap_slice_partner hT hTc hJ hJJu hJJv hH hu hv hFu hFv hne hnot).trans
    (closure_mono fun z hz ↦ ⟨hz.1, fun s ↦ ?_⟩)
  simpa only [hreversal, neg_neg] using hz.2 (-s)

end Equation

end JainFirst.UREG
