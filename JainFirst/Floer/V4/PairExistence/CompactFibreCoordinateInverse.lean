module

public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import Mathlib.Topology.IsLocalHomeomorph

/-! Uniform inverse coordinates over an actual compact set of centres. -/

public noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem injective_of_fibreDerivative_near_id (T : E →L[ℝ] E)
    (hT : ‖T - 1‖ < 1 / 2) : Injective T := by
  intro x y he
  have hd : T (x - y) = 0 := by rw [map_sub, he, sub_self]
  have hb := (T - 1).le_opNorm (x - y)
  rw [sub_apply, hd, one_apply_eq_self, zero_sub, norm_neg] at hb
  by_contra h
  have hp : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.mpr h)
  exact (not_lt_of_ge hb) ((mul_lt_mul_of_pos_right hT hp).trans (by linarith))

omit [CompleteSpace A] in
private theorem hasFDerivAt_fibreCoordinateEquiv {H : A × E → E} {p : A × E}
    (hH : DifferentiableAt ℝ H p) (hi : Injective (fiberDerivative H p)) :
    ∃ D : (A × E) ≃L[ℝ] (A × E),
      HasFDerivAt (fun z : A × E ↦ (z.1, H z)) D.toContinuousLinearMap p := by
  let L := (fderiv ℝ H p).comp (ContinuousLinearMap.inl ℝ A E)
  let T := fiberDerivative H p
  let T' : E ≃L[ℝ] E := (LinearEquiv.ofBijective T.toLinearMap
    ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩).toContinuousLinearEquiv
  let D : (A × E) ≃L[ℝ] (A × E) :=
    { toLinearEquiv :=
        { toFun := fun z ↦ (z.1, L z.1 + T' z.2)
          invFun := fun z ↦ (z.1, T'.symm (z.2 - L z.1))
          left_inv := fun ⟨v, w⟩ ↦ by simp [add_sub_cancel_left]
          right_inv := fun ⟨v, w⟩ ↦ by simp
          map_add' := fun v w ↦ by ext <;> simp [add_assoc, add_left_comm, add_comm]
          map_smul' := fun c v ↦ by ext <;> simp [smul_add] }
      continuous_toFun := continuous_fst.prodMk
        ((L.continuous.comp continuous_fst).add (T'.continuous.comp continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (T'.symm.continuous.comp (continuous_snd.sub (L.continuous.comp continuous_fst))) }
  have he : D.toContinuousLinearMap =
      (ContinuousLinearMap.fst ℝ A E).prod (fderiv ℝ H p) := by
    apply ContinuousLinearMap.ext
    intro z
    rcases z with ⟨a, x⟩
    refine Prod.ext rfl ?_
    change L a + T x = fderiv ℝ H p (a, x)
    have hsplit : (a, x) = ((a, (0 : E)) : A × E) + (0, x) := by simp
    rw [hsplit, map_add]
    rfl
  refine ⟨D, ?_⟩
  rw [he]
  exact (ContinuousLinearMap.fst ℝ A E).hasFDerivAt.prodMk hH.hasFDerivAt

omit [NormedSpace ℝ A] [NormedSpace ℝ E] [CompleteSpace A] [FiniteDimensional ℝ E] in
private theorem isOpenMap_domRestrict_of_isLocalHomeomorphOn
    {F : A × E → A × E} {N : Set (A × E)} (hN : IsOpen N)
    (hF : IsLocalHomeomorphOn F N) : IsOpenMap (N.domRestrict F) := by
  intro s hs
  let S : Set (A × E) := (Subtype.val : N → A × E) '' s
  have hS : IsOpen S := hN.isOpenMap_subtype_val s hs
  have hSN : S ⊆ N := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have hIm : (N.domRestrict F) '' s = F '' S := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [hIm]
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨x, hxS, rfl⟩
  obtain ⟨e, hxe, he⟩ := hF x (hSN hxS)
  have hopen : IsOpen (e '' (e.source ∩ S)) :=
    e.isOpen_image_of_subset_source (e.open_source.inter hS) inter_subset_left
  have hq : F x ∈ e '' (e.source ∩ S) := ⟨x, ⟨hxe, hxS⟩, congrFun he x |>.symm⟩
  exact mem_of_superset (hopen.mem_nhds hq) (by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz.2, congrFun he z⟩)

/-- A smooth family with identity vertical differential and zero value at its compact
centre has genuine smooth inverse coordinates on a uniform target ball. The source stays
inside any prescribed positive radius. -/
theorem exists_compact_fibreCoordinateInverse (H : A × E → E) {K : Set A} (hK : IsCompact K)
    {O : Set (A × E)} (hO : IsOpen O) (hH : ContDiffOn ℝ ∞ H O)
    (hKO : K ×ˢ ({0} : Set E) ⊆ O)
    (hzero : ∀ a : A, H (a, 0) = 0)
    (hcenter : ∀ a ∈ K, fiberDerivative H (a, 0) = 1)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ e : OpenPartialHomeomorph (A × E) (A × E), ∃ V : Set A, ∃ ρ > (0 : ℝ),
      IsOpen V ∧ K ⊆ V ∧ V ×ˢ ball (0 : E) ρ ⊆ e.target ∧
      K ×ˢ ({0} : Set E) ⊆ e.source ∧
      e.source ⊆ O ∩ (univ ×ˢ ball (0 : E) r₀) ∧
      (∀ p : A × E, e p = (p.1, H p)) ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  let G : A × E → A × E := fun p ↦ (p.1, H p)
  let D (p : A × E) := (fderivWithin ℝ H O p).comp (ContinuousLinearMap.inr ℝ A E)
  have hD : ContinuousOn D O :=
    (hH.continuousOn_fderivWithin hO.uniqueDiffOn (by simp)).clm_comp continuousOn_const
  have hDEq (p : A × E) (hp : p ∈ O) : D p = fiberDerivative H p := by
    change (fderivWithin ℝ H O p).comp (ContinuousLinearMap.inr ℝ A E) = _
    rw [fiberDerivative, fderivWithin_of_mem_nhds (hO.mem_nhds hp)]
  let Q := O ∩ D ⁻¹' ball (1 : E →L[ℝ] E) (1 / 2)
  have hQ : IsOpen Q := hD.isOpen_inter_preimage hO isOpen_ball
  have hQK : K ×ˢ ({0} : Set E) ⊆ Q := by
    rintro ⟨a, x⟩ h
    have hx : x = 0 := h.2
    subst x
    refine ⟨hKO h, ?_⟩
    change D (a, 0) ∈ ball (1 : E →L[ℝ] E) (1 / 2)
    rw [hDEq _ (hKO h), hcenter a h.1]
    exact mem_ball_self (by norm_num)
  obtain ⟨U, W, hU, hW, hKU, h0W, hUW⟩ :=
    generalized_tube_lemma hK isCompact_singleton hQ hQK
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))
  let R := min r r₀
  have hR : 0 < R := lt_min hr hr₀
  let N := U ×ˢ ball (0 : E) R
  have hN : IsOpen N := hU.prod isOpen_ball
  have hNQ : N ⊆ Q := fun p hp ↦ hUW ⟨hp.1, hrW
    ((ball_subset_ball (min_le_left _ _) : ball (0 : E) R ⊆ ball 0 r) hp.2)⟩
  have hNO : N ⊆ O := hNQ.trans inter_subset_left
  have hDbound (p : A × E) (hp : p ∈ N) : ‖fiberDerivative H p - 1‖ < 1 / 2 := by
    rw [← hDEq p (hNO hp)]
    exact mem_ball_iff_norm.1 (hNQ hp).2
  have hHd (p : A × E) (hp : p ∈ N) : DifferentiableAt ℝ H p :=
    ((hH p (hNO hp)).contDiffAt (hO.mem_nhds (hNO hp))).differentiableAt (by simp)
  have hG : ContDiffOn ℝ ∞ G N := contDiff_fst.contDiffOn.prodMk (hH.mono hNO)
  have hInj : InjOn G N := by
    rintro ⟨a, x⟩ hx ⟨b, y⟩ hy he
    have hab : a = b := congrArg Prod.fst he
    subst b
    have hxy : H (a, x) = H (a, y) := congrArg Prod.snd he
    let I (v : E) := H (a, v) - v
    have hI (v : E) (hv : v ∈ ball (0 : E) R) :
        HasFDerivAt I (fiberDerivative H (a, v) - 1) v :=
      (hasFDerivAt_fiberDerivative H (hHd (a, v) ⟨hx.1, hv⟩)).sub (hasFDerivAt_id v)
    have hm := (convex_ball (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun v hv ↦ (hI v hv).differentiableAt)
      (fun v hv ↦ by rw [(hI v hv).fderiv]; exact (hDbound (a, v) ⟨hx.1, hv⟩).le) hx.2 hy.2
    have hs : I y - I x = -(y - x) := by dsimp [I]; rw [hxy]; abel
    rw [hs, norm_neg] at hm
    have hn : ‖y - x‖ = 0 := by linarith [norm_nonneg (y - x)]
    exact Prod.ext rfl (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
  have hlocal (p : A × E) (hp : p ∈ N) :
      ∃ e : OpenPartialHomeomorph (A × E) (A × E),
        p ∈ e.source ∧ G = e ∧ ContDiffAt ℝ ∞ e.symm (G p) := by
    obtain ⟨A', hA'⟩ := hasFDerivAt_fibreCoordinateEquiv (hHd p hp)
      (injective_of_fibreDerivative_near_id _ (hDbound p hp))
    have hh : ContDiffAt ℝ ∞ G p := (hG p hp).contDiffAt (hN.mem_nhds hp)
    exact ⟨hh.toOpenPartialHomeomorph G hA' (by simp),
      hh.mem_toOpenPartialHomeomorph_source hA' (by simp), rfl, hh.to_localInverse hA' (by simp)⟩
  have hloc : IsLocalHomeomorphOn G N := fun p hp ↦ by
    obtain ⟨e, he, hg, _⟩ := hlocal p hp
    exact ⟨e, he, hg⟩
  let e := OpenPartialHomeomorph.ofContinuousOpenRestrict hInj.toPartialEquiv
    hG.continuousOn (isOpenMap_domRestrict_of_isLocalHomeomorphOn hN hloc) hN
  have heG : ∀ p : A × E, e p = G p := fun _ ↦ rfl
  have hes : e.source = N := rfl
  have hdiff : ContDiffOn ℝ ∞ e.symm e.target := by
    intro y hy
    let x := e.symm y
    have hx : x ∈ N := hes ▸ e.map_target hy
    obtain ⟨e', hx', hG', hi⟩ := hlocal x hx
    have heq : G x = y := (heG x).symm.trans (e.right_inv hy)
    have hnear : e.symm =ᶠ[𝓝 y] e'.symm := by
      filter_upwards [e.open_target.mem_nhds hy,
        (e.symm.continuousAt hy).preimage_mem_nhds (e'.open_source.mem_nhds hx')] with z hz ht
      have h := e'.left_inv ht
      rw [← hG', ← heG (e.symm z), e.right_inv hz] at h
      exact h.symm
    exact ((heq ▸ hi).congr_of_eventuallyEq hnear).contDiffWithinAt
  have hKS : K ×ˢ ({0} : Set E) ⊆ e.source := by
    rw [hes]
    exact prod_mono hKU (singleton_subset_iff.2 (mem_ball_self hR))
  have hKT : K ×ˢ ({0} : Set E) ⊆ e.target := by
    rintro ⟨a, x⟩ h
    have hx : x = 0 := h.2
    subst x
    have hq := e.map_source (hKS h)
    rwa [heG, show G (a, 0) = (a, 0) from Prod.ext rfl (hzero a)] at hq
  obtain ⟨V, W', hV, hW', hKV, h0W', hVW⟩ :=
    generalized_tube_lemma hK isCompact_singleton e.open_target hKT
  obtain ⟨ρ, hρ, hρW⟩ := Metric.mem_nhds_iff.1 (hW'.mem_nhds (h0W' rfl))
  refine ⟨e, V, ρ, hρ, hV, hKV, fun p hp ↦ hVW ⟨hp.1, hρW hp.2⟩, hKS, ?_, heG, hdiff⟩
  rw [hes]
  exact fun p hp ↦ ⟨hNO hp, mem_univ _, ball_subset_ball (min_le_right _ _) hp.2⟩

end JainFirst.Floer.V4
