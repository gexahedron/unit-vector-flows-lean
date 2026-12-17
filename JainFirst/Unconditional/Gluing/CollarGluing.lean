module

public import JainFirst.Unconditional.Gluing.CollarAssembly

/-!
# Gate 4, package G4-C: collars from continuous injective gluing maps

A gluing theorem produces, for each face, a family `R ↦ glue f R` of interior points indexed
by the gluing length `R > R₀ f`. This file shows that continuity and injectivity of that family
already make it a collar in the sense of `FaceCollars`: by one-dimensional invariance of domain
(`isOpen_image_of_locallyReal`), a continuous injective map from an open subset of `ℝ` into a
space locally embedded openly in `ℝ` has open image and is an open embedding. Openness of the
gluing image and continuity of its inverse therefore need no separate analytic proof.

The collar parameter is `t = 1 / R`; the collar tails are the gluing images of `R > 1 / δ`.
-/

@[expose] public noncomputable section

open Filter Function Set Topology
open scoped Topology

namespace JainFirst.Unconditional.Gluing

set_option autoImplicit false

variable {I F : Type*} [TopologicalSpace I]

/-- **One-dimensional invariance of domain.** A map continuous and injective on an open subset
of `ℝ`, into a space whose points have open neighbourhoods embedded openly in `ℝ`, sends that
open set to an open set. -/
theorem isOpen_image_of_locallyReal
    (hloc : ∀ v : I, ∃ W : Set I, IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, IsOpenEmbedding φ)
    {g : ℝ → I} {O : Set ℝ} (hO : IsOpen O) (hg : ContinuousOn g O) (hinj : InjOn g O) :
    IsOpen (g '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨t, htO, rfl⟩
  obtain ⟨W, hW, hgtW, φ, hφ⟩ := hloc (g t)
  have hgt : ContinuousAt g t := hg.continuousAt (hO.mem_nhds htO)
  have hnhds : O ∩ g ⁻¹' W ∈ 𝓝 t :=
    inter_mem (hO.mem_nhds htO) (hgt.preimage_mem_nhds (hW.mem_nhds hgtW))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  have hab : t - ε / 2 ≤ t + ε / 2 := by linarith
  have hIcc : Icc (t - ε / 2) (t + ε / 2) ⊆ O ∩ g ⁻¹' W := fun s hs ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  let k : ℝ → ℝ := fun s ↦
    φ ⟨g (projIcc _ _ hab s), (hIcc (projIcc _ _ hab s).2).2⟩
  have hk : Continuous k :=
    hφ.continuous.comp (Continuous.subtype_mk ((hg.mono fun s hs ↦ (hIcc hs).1).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (projIcc _ _ hab s).2) _)
  have hkeq : ∀ s (hs : s ∈ Icc (t - ε / 2) (t + ε / 2)), k s = φ ⟨g s, (hIcc hs).2⟩ := by
    intro s hs
    have hp : (projIcc _ _ hab s : ℝ) = s := by rw [projIcc_of_mem hab hs]
    change φ _ = φ _
    congr 1
    exact Subtype.ext (by simp only [hp])
  have hkinj : InjOn k (Icc (t - ε / 2) (t + ε / 2)) := by
    intro s hs s' hs' h
    rw [hkeq s hs, hkeq s' hs'] at h
    exact hinj (hIcc hs).1 (hIcc hs').1 (congrArg Subtype.val (hφ.injective h))
  have hta : t ∈ Ioo (t - ε / 2) (t + ε / 2) := ⟨by linarith, by linarith⟩
  have hJ : IsOpen (k '' Ioo (t - ε / 2) (t + ε / 2)) := by
    rcases hk.continuousOn.strictMonoOn_of_injOn_Icc' hab hkinj with hm | hm
    · rw [hk.continuousOn.image_Ioo_of_strictMonoOn hab hm]
      exact isOpen_Ioo
    · rw [hk.continuousOn.image_Ioo_of_strictAntiOn hab hm]
      exact isOpen_Ioo
  refine mem_of_superset ((hW.isOpenMap_subtype_val _ (hJ.preimage hφ.continuous)).mem_nhds
    ⟨⟨g t, hgtW⟩, ⟨t, hta, hkeq t (Ioo_subset_Icc_self hta)⟩, rfl⟩) ?_
  rintro _ ⟨w, ⟨s, hs, hsw⟩, rfl⟩
  have hsI := Ioo_subset_Icc_self hs
  rw [hkeq s hsI] at hsw
  exact ⟨s, (hIcc hsI).1, congrArg Subtype.val (hφ.injective hsw)⟩

namespace FaceCollars

/-- The gluing family in the collar parameter `t = 1 / R`. -/
def gluingParam (R₀ : ℝ) (glue : ℝ → I) (t : Ioo (0 : ℝ) (1 / R₀)) : I := glue (1 / (t : ℝ))

theorem one_div_mem_Ioi {R₀ : ℝ} (hR₀ : 0 < R₀) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / R₀)) :
    1 / t ∈ Ioi R₀ := by
  have h := ht.2
  rw [lt_div_iff₀ hR₀] at h
  rw [mem_Ioi, lt_div_iff₀ ht.1]
  linarith

/-- A gluing family continuous and injective for `R > R₀` is an open embedding in the
parameter `t = 1 / R`. -/
theorem isOpenEmbedding_gluingParam
    (hloc : ∀ v : I, ∃ W : Set I, IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, IsOpenEmbedding φ)
    {R₀ : ℝ} (hR₀ : 0 < R₀) {glue : ℝ → I}
    (hcont : ContinuousOn glue (Ioi R₀)) (hinj : InjOn glue (Ioi R₀)) :
    IsOpenEmbedding (gluingParam R₀ glue) := by
  have hmaps : MapsTo (fun t : ℝ ↦ 1 / t) (Ioo 0 (1 / R₀)) (Ioi R₀) :=
    fun t ht ↦ one_div_mem_Ioi hR₀ ht
  have hc' : ContinuousOn (fun t ↦ glue (1 / t)) (Ioo 0 (1 / R₀)) :=
    hcont.comp (continuousOn_const.div continuousOn_id fun t ht ↦ ht.1.ne') hmaps
  have hi' : InjOn (fun t ↦ glue (1 / t)) (Ioo 0 (1 / R₀)) := fun s hs t ht h ↦ by
    have := hinj (hmaps hs) (hmaps ht) h
    simpa only [one_div, inv_inj] using this
  refine .of_continuous_injective_isOpenMap hc'.domRestrict
    (fun s t h ↦ Subtype.ext (hi' s.2 t.2 h)) fun U hU ↦ ?_
  have hU' : IsOpen (((↑) : Ioo (0 : ℝ) (1 / R₀) → ℝ) '' U) :=
    isOpen_Ioo.isOpenMap_subtype_val U hU
  have hsub : ((↑) : Ioo (0 : ℝ) (1 / R₀) → ℝ) '' U ⊆ Ioo 0 (1 / R₀) := by
    rintro _ ⟨s, _, rfl⟩
    exact s.2
  have himage := isOpen_image_of_locallyReal hloc hU' (hc'.mono hsub) (hi'.mono hsub)
  rwa [image_image] at himage

/-- Collars from gluing families `glue f`, continuous and injective for gluing lengths
`R > R₀ f`, with parameter `t = 1 / R`. -/
def ofGluing (hloc : ∀ v : I, ∃ W : Set I, IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, IsOpenEmbedding φ)
    (R₀ : F → ℝ) (hR₀ : ∀ f, 0 < R₀ f) (glue : F → ℝ → I)
    (hcont : ∀ f, ContinuousOn (glue f) (Ioi (R₀ f)))
    (hinj : ∀ f, InjOn (glue f) (Ioi (R₀ f))) : FaceCollars I F where
  radius f := 1 / R₀ f
  radius_pos f := one_div_pos.2 (hR₀ f)
  image f := range (gluingParam (R₀ f) (glue f))
  isOpen_image f := (isOpenEmbedding_gluingParam hloc (hR₀ f) (hcont f) (hinj f)).isOpen_range
  chart f := (isOpenEmbedding_gluingParam hloc (hR₀ f) (hcont f) (hinj f)).isEmbedding.toHomeomorph

variable (hloc : ∀ v : I, ∃ W : Set I, IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, IsOpenEmbedding φ)
  (R₀ : F → ℝ) (hR₀ : ∀ f, 0 < R₀ f) (glue : F → ℝ → I)
  (hcont : ∀ f, ContinuousOn (glue f) (Ioi (R₀ f)))
  (hinj : ∀ f, InjOn (glue f) (Ioi (R₀ f)))

/-- The collar tail of parameter below `δ` is the gluing image of lengths `R > 1 / δ`. -/
theorem mem_tail_ofGluing {f : F} {δ : ℝ} (hδ : 0 < δ) {p : I} :
    p ∈ (ofGluing hloc R₀ hR₀ glue hcont hinj).tail f δ ↔
      ∃ R, R₀ f < R ∧ 1 / δ < R ∧ glue f R = p := by
  rw [mem_tail]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨1 / (t : ℝ), one_div_mem_Ioi (hR₀ f) t.2, one_div_lt_one_div_of_lt t.2.1 ht, ?_⟩
    rfl
  · rintro ⟨R, hR, hRδ, rfl⟩
    have hRpos : 0 < R := (hR₀ f).trans hR
    have ht : 1 / R ∈ Ioo (0 : ℝ) (1 / R₀ f) :=
      ⟨one_div_pos.2 hRpos, one_div_lt_one_div_of_lt (hR₀ f) hR⟩
    refine ⟨⟨1 / R, ht⟩, ?_, ?_⟩
    · change 1 / R < δ
      rwa [div_lt_iff₀ hRpos, ← div_lt_iff₀' hδ]
    · change gluingParam (R₀ f) (glue f) ⟨1 / R, ht⟩ = glue f R
      simp only [gluingParam, one_div_one_div]

/-- Eventual entry into every collar tail is eventual gluing with lengths tending to infinity. -/
theorem eventually_tail_ofGluing_iff (f : F) (seq : ℕ → I) :
    (∀ δ, 0 < δ → ∀ᶠ m in atTop, seq m ∈ (ofGluing hloc R₀ hR₀ glue hcont hinj).tail f δ) ↔
      ∀ R₁ : ℝ, ∀ᶠ m in atTop, ∃ R, R₀ f < R ∧ R₁ < R ∧ glue f R = seq m := by
  constructor
  · intro h R₁
    have hpos : 0 < max R₁ 1 := lt_max_of_lt_right one_pos
    filter_upwards [h (1 / max R₁ 1) (one_div_pos.2 hpos)] with m hm
    obtain ⟨R, hR, hRδ, hgl⟩ := (mem_tail_ofGluing hloc R₀ hR₀ glue hcont hinj
      (one_div_pos.2 hpos)).1 hm
    rw [one_div_one_div] at hRδ
    exact ⟨R, hR, (le_max_left R₁ 1).trans_lt hRδ, hgl⟩
  · intro h δ hδ
    filter_upwards [h (1 / δ)] with m hm
    exact (mem_tail_ofGluing hloc R₀ hR₀ glue hcont hinj hδ).2 hm

end FaceCollars

end JainFirst.Unconditional.Gluing
