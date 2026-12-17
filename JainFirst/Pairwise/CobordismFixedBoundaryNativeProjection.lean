module

public import JainFirst.Pairwise.CobordismFixedBoundaryTubeInverse

/-! Local injectivity of projected native points, stable under moving the projector. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "Proj" => (W →L[ℝ] E)

/-- On a neighborhood of a native centre, the compressed ambient embedding is
injective for every projector in a common open neighborhood of the centre projector. -/
theorem exists_cobordismFixedBoundary_nativeProjection_injective
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (x : M) (P : Proj)
    (hP : Injective (P.comp (mfderiv I 𝓘(ℝ, W) i x))) :
    ∃ (U : Set Proj) (V : Set M), IsOpen U ∧ IsOpen V ∧ P ∈ U ∧ x ∈ V ∧
      ∀ p ∈ U, InjOn (fun y ↦ p (i y)) V := by
  let c := extChartAt I x
  let z := c x
  let g : E → W := writtenInExtChartAt I 𝓘(ℝ, W) x i
  have hg (b : E) : g b = i (c.symm b) := rfl
  have hz : z ∈ c.target := mem_extChartAt_target x
  have hc : IsOpen c.target := isOpen_extChartAt_target x
  have hgs : ContDiffOn ℝ ∞ g c.target := by
    have hh := (contMDiff_iff.1 i.contMDiff).2 x (i x)
    apply hh.mono
    intro b hb
    refine ⟨hb, ?_⟩
    change i (c.symm b) ∈ (extChartAt 𝓘(ℝ, W) (i x)).source
    simp
  have hgz : DifferentiableAt ℝ g z :=
    (hgs.contDiffAt (hc.mem_nhds hz)).differentiableAt (by simp)
  have he : fderiv ℝ g z = mfderiv I 𝓘(ℝ, W) i x := by
    rw [(i.contMDiff.mdifferentiableAt (by simp)).mfderiv_abuse, I.range_eq_univ, fderivWithin_univ]
  let F : Proj × E → Proj × E := fun b ↦ (b.1, b.1 (g b.2))
  have hg₂ : ContDiffAt ℝ ∞ (fun b : Proj × E ↦ g b.2) (P, z) :=
    (hgs.contDiffAt (hc.mem_nhds hz)).comp (f := (Prod.snd : Proj × E → E)) (P, z) contDiff_snd.contDiffAt
  have hs : ContDiffAt ℝ ∞ F (P, z) :=
    contDiff_fst.contDiffAt.prodMk
      (contDiff_fst.contDiffAt.clm_apply hg₂)
  let D := fderiv ℝ F (P, z)
  have hD (v : Proj × E) : D v = (v.1, P (fderiv ℝ g z v.2) + v.1 (g z)) := by
    change fderiv ℝ F (P, z) v = _
    have hd := (hasFDerivAt_fst (p := (P, z))).prodMk
      ((hasFDerivAt_fst (p := (P, z))).clm_apply
        (hgz.hasFDerivAt.comp (P,z) (hasFDerivAt_snd (p := (P,z)))))
    change HasFDerivAt F _ (P, z) at hd
    rw [hd.fderiv]
    rfl
  have hI : Injective D := by
    intro u v huv
    have hUV : (u.1, _) = (v.1, _) := (hD u).symm.trans (huv.trans (hD v))
    have hf := congrArg (fun p : Proj × E ↦ p.1) hUV
    have hS : P (fderiv ℝ g z u.2) = P (fderiv ℝ g z v.2) := by
      rw [hD, hD, hf] at huv
      exact add_right_cancel (congrArg Prod.snd huv)
    rw [he] at hS
    exact Prod.ext hf (hP hS)
  let L : (Proj × E) ≃L[ℝ] (Proj × E) :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hI, LinearMap.injective_iff_surjective.1 hI⟩).toContinuousLinearEquiv
  have hl : HasFDerivAt F L.toContinuousLinearMap (P,z) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  let e := hs.toOpenPartialHomeomorph F hl (by simp)
  have hp : (P,z) ∈ e.source := hs.mem_toOpenPartialHomeomorph_source hl (by simp)
  obtain ⟨U, V₀, hU, hV₀, hPU, hzV₀, hUV⟩ :=
    isOpen_prod_iff.1 e.open_source P z hp
  let V := c.source ∩ c ⁻¹' V₀
  have hV : IsOpen V := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) hV₀
  refine ⟨U, V, hU, hV, hPU, ⟨mem_extChartAt_source x, hzV₀⟩, ?_⟩
  intro p hpu y hy y' hy' hyy'
  have hy₀ : (p, c y) ∈ e.source := hUV ⟨hpu, hy.2⟩
  have hy₁ : (p, c y') ∈ e.source := hUV ⟨hpu, hy'.2⟩
  have hF : e (p, c y) = e (p, c y') := by
    change F (p, c y) = F (p, c y')
    change (p, p (g (c y))) = (p, p (g (c y')))
    rw [hg, hg, c.left_inv hy.1, c.left_inv hy'.1]
    exact congrArg (Prod.mk p) hyy'
  have hzEq : c y = c y' := congrArg Prod.snd (e.injOn hy₀ hy₁ hF)
  exact c.injOn hy.1 hy'.1 hzEq

/-- Uniform injectivity for two native points close to any point of a compact
track. Distances are measured in the unchanged ambient embedding. -/
theorem exists_cobordismFixedBoundary_uniformNativeProjection
    {X : Type} [TopologicalSpace X] [CompactSpace X]
    (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W) (x : C(X, M)) (P : C(X, Proj))
    (hP : ∀ q, Injective ((P q).comp (mfderiv I 𝓘(ℝ, W) i (x q)))) :
    ∃ ε > (0 : ℝ), ∀ (q : X) (y z : M),
      i y - i (x q) ∈ ball (0 : W) ε →
      i z - i (x q) ∈ ball (0 : W) ε →
      P q (i y) = P q (i z) → y = z := by
  choose U V hU hV hPU hxV hInj using fun q ↦
    exists_cobordismFixedBoundary_nativeProjection_injective i (x q) (P q) (hP q)
  choose O hO hOV using fun q ↦ i.isSmoothEmbedding.isEmbedding.isInducing.isOpen_iff.1 (hV q)
  let L : X × (W × W) → W := fun b ↦ i (x b.1) + b.2.1
  let R : X × (W × W) → W := fun b ↦ i (x b.1) + b.2.2
  have hc : Continuous (fun q ↦ i (x q)) := i.contMDiff.continuous.comp x.continuous
  have hL : Continuous L := (hc.comp continuous_fst).add continuous_snd.fst
  have hR : Continuous R := (hc.comp continuous_fst).add continuous_snd.snd
  let N (q : X) : Set (X × (W × W)) :=
    (fun b ↦ P b.1) ⁻¹' U q ∩ (L ⁻¹' O q ∩ R ⁻¹' O q)
  let S := ⋃ q, N q
  have hS : IsOpen S := isOpen_iUnion fun q ↦
    ((hU q).preimage (P.continuous.comp continuous_fst)).inter
      (((hO q).preimage hL).inter ((hO q).preimage hR))
  have hSZ : (univ : Set X) ×ˢ ({0} : Set (W × W)) ⊆ S := by
    rintro ⟨q, b⟩ ⟨_, hb⟩
    have hb' : b = 0 := hb
    subst b
    have hx : i (x q) ∈ O q := by
      change x q ∈ i ⁻¹' O q
      rw [hOV q]
      exact hxV q
    exact mem_iUnion.2 ⟨q, hPU q, by simpa [L] using hx, by simpa [R] using hx⟩
  obtain ⟨U', B, _, hB, hU', h0B, hUB⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hS hSZ
  obtain ⟨ε, hε, hεB⟩ := Metric.mem_nhds_iff.1 (hB.mem_nhds (h0B rfl))
  refine ⟨ε, hε, ?_⟩
  intro q y z hy hz hEq
  let b := (i y - i (x q), i z - i (x q))
  have hb : b ∈ ball (0 : W × W) ε := by
    rw [show (0 : W × W) = ((0 : W), (0 : W)) from rfl, ← ball_prod_same]
    exact ⟨hy, hz⟩
  have hqb : (q, b) ∈ S := hUB ⟨hU' (mem_univ q), hεB hb⟩
  obtain ⟨q', hq', hY, hZ⟩ := mem_iUnion.1 hqb
  have hyO : i y ∈ O q' := by
    change i (x q) + (i y - i (x q)) ∈ O q' at hY
    simpa [add_comm (i (x q))] using hY
  have hzO : i z ∈ O q' := by
    change i (x q) + (i z - i (x q)) ∈ O q' at hZ
    simpa [add_comm (i (x q))] using hZ
  exact hInj q' (P q) hq' ((hOV q') ▸ hyO) ((hOV q') ▸ hzO) hEq

end JainFirst.Pairwise
