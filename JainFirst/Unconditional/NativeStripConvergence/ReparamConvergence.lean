module

public import JainFirst.Unconditional.NativeStripConvergence.ReparamRelation
import all JainFirst.NativeInterface.V2.Boundary

/-!
# Lane `native_strip_convergence`, Agent R: native convergence through reparametrizations

`ObsConverges u b` is native convergence `NativeInterface.V2.ParametrizedConverges u b` without
its equation clause (convergence of the pulled-back one-forms and almost complex structures):
every other clause is kept literally. `ParametrizedConverges` implies it.

`obsConverges_of_reparamData`: if `b` and `c` are related by observable reparametrization data
(`ReparamData`, relabelling `e` and component automorphisms `ρ`), then `ObsConverges u c`
implies `ObsConverges u b`, with the gauges `ρ v` followed by the gauges of `e v`. Sources,
loci, labelled sides, end points, node and break points are transported by the sphere
automorphisms, and every clause quantifying over compact sets, neighbourhoods or charts is
transported by them (`AllChartMapConverges` quantifies over all sphere charts and absorbs `ρ`).

`obsConverges_of_fullConverges`: `FullConverges u ⟦b⟧` implies `ObsConverges u b` for the
given representative `b` itself.

The equation clause is not transported: it is stated in affine coordinates with the derivative
of the gauge and all iterated derivatives, and its transport through a fixed Möbius map would
need a uniform higher chain rule; the strip reading does not use it.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti Topology JainFirst.Floer
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeStripConvergence

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  (D : NativeInterface.Geometry (form := form) L) (J : O → SmoothAlmostComplexStructure I M)
  {n : ℕ} (X : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ))
  (z : D.Generators (X 0) (X (Fin.last n)))

/-- Native convergence `ParametrizedConverges` without its equation clause; all other clauses
are literally those of `ParametrizedConverges`. -/
def ObsConverges (u : ℕ → D.Configurations X x z) (b : ParametrizedBuilding D J) : Prop :=
  ∃ r : Fin (b.val.edges + 1) → ℕ → Floer.SphereAutomorphism,
    (∀ v, AllChartMapConverges (I := I)
      (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
      ((b.val.component v).map D J) (r v) (buildingLocus D J b v)) ∧
    (∀ v (K : Set (OnePoint ℂ)), IsCompact K → K ⊆ buildingLocus D J b v →
      ∀ᶠ m in atTop, MapsTo (r v m) K
        ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface)) ∧
    (∀ v, ∀ K : Set ℂ, IsCompact K →
      K ⊆ smoothBuildingLocus D J b v →
      (∀ e, ∀ p q, b.val.link e = .node p q →
        (b.val.parent e = v → p ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K) ∧
        (e.succ = v → q ∉ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' K)) →
      ∀ y : M, (∀ w ∈ K, (b.val.component v).map D J (w : OnePoint ℂ) ∈
        (extChartAt I y).source) → ∀ k : ℕ,
        TendstoUniformlyOn
          (fun m ↦ iteratedFDerivWithin ℝ k
            (fun w : ℂ ↦ extChartAt I y ((u m).val.2.solution.toFun
              (((r v m) (w : OnePoint ℂ)).elim 0 id)))
              (smoothBuildingLocus D J b v))
          (iteratedFDerivWithin ℝ k
            (fun w : ℂ ↦ extChartAt I y ((b.val.component v).map D J (w : OnePoint ℂ)))
              (smoothBuildingLocus D J b v))
          atTop K) ∧
    (∀ e p q, b.val.link e = .node p q →
      ∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
        (∀ U ∈ 𝓝 p, ∀ᶠ m in atTop,
        MapsTo ((r (b.val.parent e) m).symm ∘ r e.succ m) K U) ∧
      (∀ K' : Set (OnePoint ℂ), IsCompact K' → K' ⊆ {p}ᶜ →
        ∀ U' ∈ 𝓝 q, ∀ᶠ m in atTop,
          MapsTo ((r e.succ m).symm ∘ r (b.val.parent e) m) K' U')) ∧
    (∀ v K, IsCompact K → K ⊆ smoothBuildingLocus D J b v →
      ∀ᶠ m in atTop, ∀ w ∈ K,
        (r v m) (w : OnePoint ℂ) ∈
          (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface) ∧
    (∀ e i j, b.val.link e = .breaking i j →
      ∃ p q, (b.val.component (b.val.parent e)).endPoint D J i = some p ∧
        (b.val.component e.succ).endPoint D J j = some q ∧
        (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
          ∀ U ∈ 𝓝 p, ∀ᶠ m in atTop,
            MapsTo ((r (b.val.parent e) m).symm ∘ r e.succ m) K U) ∧
        (∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {p}ᶜ →
          ∀ U ∈ 𝓝 q, ∀ᶠ m in atTop,
            MapsTo ((r e.succ m).symm ∘ r (b.val.parent e) m) K U)) ∧
    (∃ external : Fin (n + 1) → Fin (b.val.edges + 1) × ℕ,
      Function.Injective external ∧
      (∀ i, ((b.val.component (external i).1).ends D J)[(external i).2]? =
        some (D.endPaths X x z i)) ∧
      (∀ v i chord, ((b.val.component v).ends D J)[i]? = some chord →
        (∀ e k l, b.val.link e = .breaking k l →
          ¬ (b.val.parent e = v ∧ k = i) ∧ ¬ (e.succ = v ∧ l = i)) →
        ∃ j, external j = (v, i)) ∧
      (∀ i q, (b.val.component (external i).1).endPoint D J (external i).2 = some q →
        Tendsto (fun m ↦ (r (external i).1 m).symm
          ((u m).val.1.puncture i : OnePoint ℂ)) atTop (𝓝 q)) ∧
      external 0 = (0, 0)) ∧
    (∀ v a K, IsCompact K → K ⊆ smoothBuildingLocus D J b v →
      (∀ w ∈ K, (w : OnePoint ℂ) ∈ (b.val.component v).side D J a) →
      ∀ᶠ m in atTop, ∀ w ∈ K, ∃ j,
        Floer.FloerGeometry.sideLabels X j = a ∧
        (((r v m) (w : OnePoint ℂ)).elim 0 id) ∈ (u m).val.1.side j) ∧
    Tendsto (fun m ↦ (u m).val.2.solution.energy) atTop (𝓝 (b.energy D J)) ∧
    (∀ᶠ m in atTop, D.configurationClass X x z (u m) = b.class D J)

variable {D J X x z}

/-- Native convergence gives the observable convergence (the equation clause is dropped). -/
theorem obsConverges_of_parametrizedConverges {u : ℕ → D.Configurations X x z}
    {b : ParametrizedBuilding D J} (h : ParametrizedConverges D J X x z u b) :
    ObsConverges D J X x z u b := by
  obtain ⟨r, h1, h2, h3, h4, h5, h6, h7, h8, -, h10, h11⟩ := h
  exact ⟨r, h1, h2, h3, h4, h5, h6, h7, h8, h10, h11⟩

/-- Collapse of relative gauges is transported by fixed sphere automorphisms. -/
theorem collapse_transport {A B : ℕ → SphereAutomorphism} (σ τ : SphereAutomorphism)
    {p q : OnePoint ℂ}
    (h : ∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {τ q}ᶜ →
      ∀ U ∈ 𝓝 (σ p), ∀ᶠ m in atTop, MapsTo ((A m).symm ∘ B m) K U) :
    ∀ K : Set (OnePoint ℂ), IsCompact K → K ⊆ {q}ᶜ →
      ∀ U ∈ 𝓝 p, ∀ᶠ m in atTop, MapsTo ((σ.trans (A m)).symm ∘ τ.trans (B m)) K U := by
  intro K hK hKq U hU
  have hU' : σ.symm ⁻¹' U ∈ 𝓝 (σ p) :=
    σ.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [σ.symm_apply_apply])
  have hK' : τ '' K ⊆ {τ q}ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ hwq
    exact hKq hw (sphereAutomorphism_injective τ hwq)
  filter_upwards [h (τ '' K) (hK.image τ.continuous) hK' _ hU'] with m hm w hw
  exact hm (mem_image_of_mem _ hw)

/-- The affine smooth clause of a component follows from its all-chart clause at the identity
chart. -/
theorem affine_of_allChart {u : ℕ → D.Configurations X x z} {b : ParametrizedBuilding D J}
    {r : ℕ → SphereAutomorphism} (v : Fin (b.val.edges + 1))
    (h : AllChartMapConverges (I := I)
      (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
      ((b.val.component v).map D J) r (buildingLocus D J b v))
    (K : Set ℂ) (hK : IsCompact K) (hKS : K ⊆ smoothBuildingLocus D J b v) (y : M)
    (hy : ∀ w ∈ K, (b.val.component v).map D J (w : OnePoint ℂ) ∈ (extChartAt I y).source)
    (k : ℕ) :
    TendstoUniformlyOn
      (fun m ↦ iteratedFDerivWithin ℝ k
        (fun w : ℂ ↦ extChartAt I y ((u m).val.2.solution.toFun
          (((r m) (w : OnePoint ℂ)).elim 0 id)))
          (smoothBuildingLocus D J b v))
      (iteratedFDerivWithin ℝ k
        (fun w : ℂ ↦ extChartAt I y ((b.val.component v).map D J (w : OnePoint ℂ)))
          (smoothBuildingLocus D J b v))
      atTop K := by
  have hσ := h (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) K hK (fun w hw ↦ hKS hw) y hy k
  have hS : {w : ℂ | (Diffeomorph.refl 𝓘(ℂ) (OnePoint ℂ) ∞) (w : OnePoint ℂ) ∈
      buildingLocus D J b v} = smoothBuildingLocus D J b v := rfl
  dsimp only at hσ
  rw [hS] at hσ
  refine hσ.congr (Eventually.of_forall fun m w hw ↦ ?_)
  refine iteratedFDerivWithin_congr (fun z hz ↦ ?_) (hKS hw) k
  simp only [Diffeomorph.coe_refl, id]
  induction (r m) (z : OnePoint ℂ) using OnePoint.rec <;> rfl

/-- A point is in the locus of a component of `b` exactly when its image is in the locus of
the corresponding component of `c`. -/
theorem ReparamData.mem_buildingLocus_iff {b c : ParametrizedBuilding D J}
    (h : ReparamData D J b c) (v : Fin (b.val.edges + 1)) (w : OnePoint ℂ) :
    h.reparam v w ∈ buildingLocus D J c (h.vertex v) ↔ w ∈ buildingLocus D J b v := by
  constructor
  · rintro ⟨hsrc, hnode⟩
    refine ⟨?_, fun i p q hl ↦ ?_⟩
    · rw [← h.source v] at hsrc
      exact (sphereAutomorphism_injective _).mem_set_image.1 hsrc
    · have hl' : c.val.link (h.edge i) =
          .node (h.reparam (b.val.parent i) p) (h.reparam i.succ q) := by
        rw [h.link, hl]
        rfl
      obtain ⟨h1, h2⟩ := hnode (h.edge i) _ _ hl'
      refine ⟨fun hp hwp ↦ ?_, fun hs hwq ↦ ?_⟩
      · subst hp hwp
        exact h1 (h.vertex_parent i).symm rfl
      · subst hs hwq
        exact h2 (h.vertex_succ i).symm rfl
  · rintro ⟨hsrc, hnode⟩
    refine ⟨?_, fun j p' q' hl ↦ ?_⟩
    · rw [← h.source v]
      exact mem_image_of_mem _ hsrc
    · have hl' := h.link (h.edge.symm j)
      rw [Equiv.apply_symm_apply, hl] at hl'
      obtain ⟨p, q, hpq, rfl, rfl⟩ := linkMap_node hl'.symm
      obtain ⟨h1, h2⟩ := hnode (h.edge.symm j) p q hpq
      refine ⟨fun hp hwp ↦ ?_, fun hs hwq ↦ ?_⟩
      · have hv : b.val.parent (h.edge.symm j) = v := by
          apply h.vertex.injective
          rw [h.vertex_parent, Equiv.apply_symm_apply, hp]
        subst hv
        exact h1 rfl (sphereAutomorphism_injective _ hwp)
      · have hv : (h.edge.symm j).succ = v := by
          apply h.vertex.injective
          rw [h.vertex_succ, Equiv.apply_symm_apply, hs]
        subst hv
        exact h2 rfl (sphereAutomorphism_injective _ hwq)

/-- **Transport of observable native convergence.** If `b` and `c` are related by observable
reparametrization data, observable native convergence to `c` gives observable native
convergence to `b`, with the gauges `ρ v` followed by the gauges of the component `e v`. -/
theorem obsConverges_of_reparamData {u : ℕ → D.Configurations X x z}
    {b c : ParametrizedBuilding D J} (h : ReparamData D J b c)
    (hc : ObsConverges D J X x z u c) : ObsConverges D J X x z u b := by
  obtain ⟨r, h1, h2, -, h4, -, h6, h7, h8, h10, h11⟩ := hc
  set ρ := h.reparam with hρ
  set e := h.vertex with he
  set f := h.edge with hf
  -- the all-chart clause
  have H1 : ∀ v, AllChartMapConverges (I := I)
      (fun m w ↦ w.elim ((u m).val.2.solution.toFun 0) (u m).val.2.solution.toFun)
      ((b.val.component v).map D J) (fun m ↦ (ρ v).trans (r (e v) m))
      (buildingLocus D J b v) := by
    intro v σ K hK hKσ y hy k
    have hsrcK : ∀ w ∈ K, σ (w : OnePoint ℂ) ∈ (b.val.component v).source D J :=
      fun w hw ↦ (hKσ w hw).1
    have hσ := h1 (e v) (σ.trans (ρ v)) K hK
      (fun w hw ↦ (h.mem_buildingLocus_iff v _).2 (hKσ w hw)) y
      (fun w hw ↦ by
        change (c.val.component (e v)).map D J (ρ v (σ (w : OnePoint ℂ))) ∈ _
        rw [← h.map v _ (hsrcK w hw)]
        exact hy w hw) k
    have hS : {w : ℂ | (σ.trans (ρ v)) (w : OnePoint ℂ) ∈ buildingLocus D J c (e v)} =
        {w : ℂ | σ (w : OnePoint ℂ) ∈ buildingLocus D J b v} := by
      ext w
      exact h.mem_buildingLocus_iff v _
    dsimp only at hσ ⊢
    rw [hS] at hσ
    have hKS : K ⊆ {w : ℂ | σ (w : OnePoint ℂ) ∈ buildingLocus D J b v} := hKσ
    refine (hσ.congr (Eventually.of_forall fun m w hw ↦ rfl)).congr_right fun w hw ↦ ?_
    refine iteratedFDerivWithin_congr (fun w' hw' ↦ ?_) (hKS hw) k
    change extChartAt I y ((c.val.component (e v)).map D J (ρ v (σ (w' : OnePoint ℂ)))) =
      extChartAt I y ((b.val.component v).map D J (σ (w' : OnePoint ℂ)))
    rw [← h.map v _ hw'.1]
  -- the containment clause
  have H2 : ∀ v (K : Set (OnePoint ℂ)), IsCompact K → K ⊆ buildingLocus D J b v →
      ∀ᶠ m in atTop, MapsTo ((ρ v).trans (r (e v) m)) K
        ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' (u m).val.1.surface) := by
    intro v K hK hKl
    filter_upwards [h2 (e v) ((ρ v) '' K) (hK.image (ρ v).continuous) (by
      rintro _ ⟨w, hw, rfl⟩
      exact (h.mem_buildingLocus_iff v w).2 (hKl hw))] with m hm w hw
    exact hm (mem_image_of_mem _ hw)
  refine ⟨fun v m ↦ (ρ v).trans (r (e v) m), H1, H2,
    fun v K hK hKS _ y hy k ↦ affine_of_allChart v (H1 v) K hK hKS y hy k, ?_,
    fun v K hK hKS ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- node clauses
    intro i p q hl K hK hKq
    have hl' : c.val.link (f i) = .node (ρ (b.val.parent i) p) (ρ i.succ q) := by
      rw [hf, h.link, hl]
      rfl
    have H := h4 (f i) _ _ hl'
    rw [hf, ← h.vertex_parent, ← h.vertex_succ] at H
    refine ⟨fun U hU ↦ ?_, fun K' hK' hK'p U' hU' ↦ ?_⟩
    · exact collapse_transport (A := fun m ↦ r (e (b.val.parent i)) m)
        (B := fun m ↦ r (e i.succ) m) (ρ (b.val.parent i)) (ρ i.succ)
        (fun K hK hKq U hU ↦ (H K hK hKq).1 U hU) K hK hKq U hU
    · exact collapse_transport (A := fun m ↦ r (e i.succ) m)
        (B := fun m ↦ r (e (b.val.parent i)) m) (ρ i.succ) (ρ (b.val.parent i))
        (fun K hK hKq U hU ↦ (H ∅ isCompact_empty (empty_subset _)).2 K hK hKq U hU)
        K' hK' hK'p U' hU'
  · -- domain clause from the containment clause
    filter_upwards [H2 v ((fun w : ℂ ↦ (w : OnePoint ℂ)) '' K)
      (hK.image OnePoint.continuous_coe) (by
        rintro _ ⟨w, hw, rfl⟩
        exact hKS hw)] with m hm w hw
    exact hm (mem_image_of_mem _ hw)
  · -- breaking clauses
    intro i k l hl
    have hl' : c.val.link (f i) = .breaking k l := by
      rw [hf, h.link, hl]
      rfl
    obtain ⟨p', q', hp', hq', H1', H2'⟩ := h6 (f i) k l hl'
    have hP := h.endPoint (b.val.parent i) k
    rw [h.vertex_parent, ← hf, hp'] at hP
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hP
    have hS := h.endPoint i.succ l
    rw [h.vertex_succ, ← hf, hq'] at hS
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 hS
    rw [hf, ← h.vertex_parent, ← h.vertex_succ] at H1' H2'
    exact ⟨p, q, hp, hq, collapse_transport _ _ H1', collapse_transport _ _ H2'⟩
  · -- external ends
    obtain ⟨ext, hinj, hends, hcomplete, hlim, hroot⟩ := h7
    refine ⟨fun j ↦ (e.symm (ext j).1, (ext j).2), ?_, ?_, ?_, ?_, ?_⟩
    · intro j j' hjj'
      apply hinj
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hjj'
      exact Prod.ext hjj'.1 hjj'.2
    · intro j
      dsimp only
      rw [h.ends, ← he, Equiv.apply_symm_apply]
      exact hends j
    · intro v k chord hch hfree
      rw [h.ends] at hch
      obtain ⟨j, hj⟩ := hcomplete (e v) k chord hch (fun j' k' l' hl' ↦ by
        have hl := h.link (f.symm j')
        rw [← hf, Equiv.apply_symm_apply, hl'] at hl
        obtain ⟨h1', h2'⟩ := hfree (f.symm j') k' l' (linkMap_breaking hl.symm)
        refine ⟨fun hpk ↦ h1' ⟨?_, hpk.2⟩, fun hsl ↦ h2' ⟨?_, hsl.2⟩⟩
        · apply e.injective
          rw [he, h.vertex_parent, ← hf, Equiv.apply_symm_apply, hpk.1]
        · apply e.injective
          rw [he, h.vertex_succ, ← hf, Equiv.apply_symm_apply, hsl.1])
      refine ⟨j, ?_⟩
      dsimp only
      rw [hj, Equiv.symm_apply_apply]
    · intro j q hq
      have hE := h.endPoint (e.symm (ext j).1) (ext j).2
      rw [hq, ← he, Equiv.apply_symm_apply, Option.map_some] at hE
      have hlim' := hlim j _ hE.symm
      have hcomp := ((ρ (e.symm (ext j).1)).symm.continuous.tendsto _).comp hlim'
      rw [Diffeomorph.symm_apply_apply] at hcomp
      refine hcomp.congr fun m ↦ ?_
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rfl
    · -- the output end stays end `0` of the root: the relabelling fixes the root
      show (e.symm (ext 0).1, (ext 0).2) = ((0 : Fin (b.val.edges + 1)), (0 : ℕ))
      rw [hroot, Prod.mk.injEq]
      exact ⟨(Equiv.symm_apply_eq e).2 h.vertex_zero.symm, rfl⟩
  · -- labelled sides
    intro v a K hK hKS hside
    have hside' : ∀ w ∈ K, ρ v (w : OnePoint ℂ) ∈ (c.val.component (e v)).side D J a := by
      intro w hw
      rw [← h.side v a]
      exact mem_image_of_mem _ (hside w hw)
    have hinf : ∀ w ∈ K, ρ v (w : OnePoint ℂ) ≠ OnePoint.infty := fun w hw hinf ↦
      infty_not_mem_side D J _ a (hinf ▸ hside' w hw)
    set K' : Set ℂ := (fun z : ℂ ↦ (z : OnePoint ℂ)) ⁻¹'
      ((ρ v) '' ((fun z : ℂ ↦ (z : OnePoint ℂ)) '' K)) with hK'
    have hK'c : IsCompact K' := by
      refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage'
        ((hK.image OnePoint.continuous_coe).image (ρ v).continuous) ?_
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hinf w hw)
      exact ⟨z, hz⟩
    have hmem : ∀ w ∈ K, ∃ z' ∈ K', (z' : OnePoint ℂ) = ρ v (w : OnePoint ℂ) := by
      intro w hw
      obtain ⟨z', hz'⟩ := OnePoint.ne_infty_iff_exists.1 (hinf w hw)
      exact ⟨z', by rw [hK', mem_preimage, hz']; exact mem_image_of_mem _ (mem_image_of_mem _ hw),
        hz'⟩
    have hK'S : K' ⊆ smoothBuildingLocus D J c (e v) := by
      rintro z' ⟨_, ⟨w, hw, rfl⟩, hz'⟩
      change (z' : OnePoint ℂ) ∈ buildingLocus D J c (e v)
      dsimp only at hz'
      rw [← hz']
      exact (h.mem_buildingLocus_iff v _).2 (hKS hw)
    have hK'side : ∀ z' ∈ K', (z' : OnePoint ℂ) ∈ (c.val.component (e v)).side D J a := by
      rintro z' ⟨_, ⟨w, hw, rfl⟩, hz'⟩
      dsimp only at hz'
      rw [← hz']
      exact hside' w hw
    filter_upwards [h8 (e v) a K' hK'c hK'S hK'side] with m hm w hw
    obtain ⟨z', hz'K, hz'⟩ := hmem w hw
    obtain ⟨j, hj, hjs⟩ := hm z' hz'K
    refine ⟨j, hj, ?_⟩
    change ((r (e v) m) (ρ v (w : OnePoint ℂ))).elim 0 id ∈ _
    rw [← hz']
    exact hjs
  · rw [h.energy]
    exact h10
  · exact h11.mono fun m hm ↦ hm.trans h.class_eq.symm

/-- **Native convergence to a class, read on any representative.** If a sequence converges
natively to the class of `b` in `FullBuilding`, it converges observably to `b` itself. -/
theorem obsConverges_of_fullConverges {u : ℕ → D.Configurations X x z}
    {b : ParametrizedBuilding D J}
    (h : FullConverges D J X x z u (Quotient.mk (buildingSetoid D J) b)) :
    ObsConverges D J X x z u b := by
  obtain ⟨c, hc, hconv⟩ := h
  obtain ⟨hd⟩ := nonempty_reparamData_of_mk_eq hc
  exact obsConverges_of_reparamData hd (obsConverges_of_parametrizedConverges hconv)

end JainFirst.Unconditional.NativeStripConvergence
