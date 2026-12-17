module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.LocalAtTarget
public import TauCeti.Geometry.Manifold.Boundary.OneDimensional

/-!
# Gate 4, package G4-A: compact one-manifolds assembled from gluing collars

`NativeInterface.V2.CompactificationAcceptance` asks, for every positive arity and class,
for a topology and a half-line atlas on `OneDimensionalPolygons ⊕ faces` that is compact,
Hausdorff and first countable, with `Sum.inl` an open dense embedding, boundary exactly the
faces, and sequential convergence of interior sequences equal to a prescribed geometric
convergence relation `conv`.

This file constructs that topology from the outputs of gluing and compactness, for an
arbitrary interior space `I`, face type `F` and relation `conv : (ℕ → I) → I ⊕ F → Prop`:

* a **collar** at each face: an open `U f ⊆ I` with `Ioo 0 (ε f) ≃ₜ U f`, such that `conv seq
  (inr f)` holds exactly when `seq` eventually enters every collar tail (`FaceCollars`);
* at interior points `conv` is convergence in `I`;
* limits for `conv` are unique, every interior sequence has a `conv`-convergent subsequence;
* `I` is locally an open subset of `ℝ` and Lindelöf, and `F` is finite.

The topology (`FaceCollars.topology`) declares `S` open when its interior trace is open and
it contains a collar tail at each of its faces. Hausdorffness, first countability,
compactness and the half-line atlas (via Tau Ceti's local-model assembly) are proved here.
Nothing about Floer theory is assumed; the hypotheses are exactly what gluing (collars)
and Gate 3 (uniqueness, interior identity, sequential compactness) must provide.
-/

@[expose] public noncomputable section

open Filter Function Set Topology TauCeti
open scoped Manifold Topology

namespace JainFirst.Unconditional.Gluing

set_option autoImplicit false

/-- Gluing collars at the faces `F` of an interior space `I`: an open image and a homeomorphism
from a parameter interval, the parameter tending to `0` at the face. -/
structure FaceCollars (I F : Type*) [TopologicalSpace I] where
  /-- Length of the collar parameter interval. -/
  radius : F → ℝ
  radius_pos : ∀ f, 0 < radius f
  /-- The image of the collar in the interior. -/
  image : F → Set I
  isOpen_image : ∀ f, IsOpen (image f)
  /-- The collar homeomorphism. -/
  chart : ∀ f, Ioo (0 : ℝ) (radius f) ≃ₜ image f

namespace FaceCollars

variable {I F : Type*} [TopologicalSpace I] (κ : FaceCollars I F)

/-- The points of the collar at `f` with parameter below `δ`. -/
def tail (f : F) (δ : ℝ) : Set I :=
  ((↑) : κ.image f → I) '' (κ.chart f '' {t | (t : ℝ) < δ})

theorem mem_tail {f : F} {δ : ℝ} {p : I} :
    p ∈ κ.tail f δ ↔ ∃ t : Ioo (0 : ℝ) (κ.radius f), (t : ℝ) < δ ∧ (κ.chart f t : I) = p := by
  simp only [tail, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩

theorem chart_mem_tail {f : F} {δ : ℝ} (t : Ioo (0 : ℝ) (κ.radius f)) (ht : (t : ℝ) < δ) :
    (κ.chart f t : I) ∈ κ.tail f δ :=
  κ.mem_tail.2 ⟨t, ht, rfl⟩

theorem tail_mono (f : F) {δ δ' : ℝ} (h : δ ≤ δ') : κ.tail f δ ⊆ κ.tail f δ' :=
  image_mono (image_mono fun _ ht ↦ lt_of_lt_of_le ht h)

theorem isOpen_tail (f : F) (δ : ℝ) : IsOpen (κ.tail f δ) :=
  (κ.isOpen_image f).isOpenMap_subtype_val _
    ((κ.chart f).isOpenMap _ (isOpen_lt continuous_subtype_val continuous_const))

theorem tail_nonempty (f : F) {δ : ℝ} (hδ : 0 < δ) : (κ.tail f δ).Nonempty := by
  have hm : 0 < min δ (κ.radius f) := lt_min hδ (κ.radius_pos f)
  have hs : min δ (κ.radius f) / 2 < min δ (κ.radius f) := half_lt_self hm
  exact ⟨_, κ.chart_mem_tail ⟨min δ (κ.radius f) / 2, half_pos hm,
    hs.trans_le (min_le_right _ _)⟩ (hs.trans_le (min_le_left _ _))⟩

/-- The collar topology on `I ⊕ F`: a set is open when its interior trace is open and it
contains a collar tail at each of its faces. -/
@[instance_reducible]
protected def topology : TopologicalSpace (I ⊕ F) where
  IsOpen S := IsOpen (Sum.inl ⁻¹' S) ∧
    ∀ f, Sum.inr f ∈ S → ∃ δ, 0 < δ ∧ Sum.inl '' κ.tail f δ ⊆ S
  isOpen_univ := ⟨isOpen_univ, fun _ _ ↦ ⟨1, one_pos, subset_univ _⟩⟩
  isOpen_inter S T hS hT := ⟨hS.1.inter hT.1, fun f hf ↦ by
    obtain ⟨δ, hδ, hδS⟩ := hS.2 f hf.1
    obtain ⟨δ', hδ', hδT⟩ := hT.2 f hf.2
    exact ⟨min δ δ', lt_min hδ hδ', subset_inter
      ((image_mono (κ.tail_mono f (min_le_left _ _))).trans hδS)
      ((image_mono (κ.tail_mono f (min_le_right _ _))).trans hδT)⟩⟩
  isOpen_sUnion 𝒮 h := ⟨by
      rw [preimage_sUnion]
      exact isOpen_biUnion fun S hS ↦ (h S hS).1, fun f hf ↦ by
    obtain ⟨S, hS, hfS⟩ := mem_sUnion.1 hf
    obtain ⟨δ, hδ, hδS⟩ := (h S hS).2 f hfS
    exact ⟨δ, hδ, hδS.trans (subset_sUnion_of_mem hS)⟩⟩

/-- `I ⊕ F` carrying the collar topology. -/
def Space (_κ : FaceCollars I F) : Type _ := I ⊕ F

instance : TopologicalSpace κ.Space := κ.topology

/-- The interior inclusion into the collar space. -/
def inl (v : I) : κ.Space := Sum.inl v

/-- The face inclusion into the collar space. -/
def inr (f : F) : κ.Space := Sum.inr f

theorem inl_injective : Injective κ.inl := Sum.inl_injective

theorem inl_ne_inr (v : I) (f : F) : κ.inl v ≠ κ.inr f := Sum.inl_ne_inr

theorem inr_injective : Injective κ.inr := Sum.inr_injective

theorem isOpen_iff {S : Set κ.Space} :
    IsOpen S ↔ IsOpen (κ.inl ⁻¹' S) ∧ ∀ f, κ.inr f ∈ S → ∃ δ, 0 < δ ∧ κ.inl '' κ.tail f δ ⊆ S :=
  Iff.rfl

theorem continuous_inl : Continuous κ.inl :=
  continuous_def.2 fun _ hS ↦ ((κ.isOpen_iff).1 hS).1

theorem isOpenMap_inl : IsOpenMap κ.inl := by
  intro U hU
  refine (κ.isOpen_iff).2 ⟨?_, fun f hf ↦ ?_⟩
  · rwa [κ.inl_injective.preimage_image]
  · obtain ⟨_, _, h⟩ := hf
    exact (κ.inl_ne_inr _ _ h).elim

theorem isOpenEmbedding_inl : IsOpenEmbedding κ.inl :=
  .of_continuous_injective_isOpenMap κ.continuous_inl κ.inl_injective κ.isOpenMap_inl

/-- The basic neighbourhoods of a face. -/
def nbhd (f : F) (δ : ℝ) : Set κ.Space := insert (κ.inr f) (κ.inl '' κ.tail f δ)

theorem inl_mem_nbhd {f : F} {δ : ℝ} {p : I} : κ.inl p ∈ κ.nbhd f δ ↔ p ∈ κ.tail f δ := by
  simp only [nbhd, mem_insert_iff, mem_image]
  constructor
  · rintro (h | ⟨q, hq, h⟩)
    · exact (κ.inl_ne_inr _ _ h).elim
    · rwa [← κ.inl_injective h]
  · exact fun h ↦ Or.inr ⟨p, h, rfl⟩

theorem inr_mem_nbhd_iff {f g : F} {δ : ℝ} : κ.inr g ∈ κ.nbhd f δ ↔ g = f := by
  simp only [nbhd, mem_insert_iff, mem_image]
  constructor
  · rintro (h | ⟨q, _, h⟩)
    · exact κ.inr_injective h
    · exact (κ.inl_ne_inr _ _ h).elim
  · rintro rfl
    exact Or.inl rfl

theorem nbhd_mono (f : F) {δ δ' : ℝ} (h : δ ≤ δ') : κ.nbhd f δ ⊆ κ.nbhd f δ' :=
  insert_subset_insert (image_mono (κ.tail_mono f h))

theorem isOpen_nbhd (f : F) {δ : ℝ} (hδ : 0 < δ) : IsOpen (κ.nbhd f δ) := by
  refine (κ.isOpen_iff).2 ⟨?_, fun g hg ↦ ?_⟩
  · have : κ.inl ⁻¹' κ.nbhd f δ = κ.tail f δ := by
      ext p
      exact κ.inl_mem_nbhd
    rw [this]
    exact κ.isOpen_tail f δ
  · rw [κ.inr_mem_nbhd_iff.1 hg]
    exact ⟨δ, hδ, subset_insert _ _⟩

theorem nhds_inr_hasBasis (f : F) :
    (𝓝 (κ.inr f)).HasBasis (fun δ : ℝ ↦ 0 < δ) (κ.nbhd f) := by
  refine ⟨fun S ↦ ⟨fun hS ↦ ?_, fun ⟨δ, hδ, h⟩ ↦ ?_⟩⟩
  · obtain ⟨O, hOS, hO, hfO⟩ := mem_nhds_iff.1 hS
    obtain ⟨δ, hδ, hδO⟩ := ((κ.isOpen_iff).1 hO).2 f hfO
    exact ⟨δ, hδ, insert_subset_iff.2 ⟨hOS hfO, hδO.trans hOS⟩⟩
  · exact mem_of_superset ((κ.isOpen_nbhd f hδ).mem_nhds (mem_insert _ _)) h

theorem tendsto_inl_nhds_inr_iff (seq : ℕ → I) (f : F) :
    Tendsto (κ.inl ∘ seq) atTop (𝓝 (κ.inr f)) ↔
      ∀ δ, 0 < δ → ∀ᶠ m in atTop, seq m ∈ κ.tail f δ := by
  rw [(κ.nhds_inr_hasBasis f).tendsto_right_iff]
  simp only [comp_apply, κ.inl_mem_nbhd]

theorem tendsto_inl_nhds_inl_iff (seq : ℕ → I) (v : I) :
    Tendsto (κ.inl ∘ seq) atTop (𝓝 (κ.inl v)) ↔ Tendsto seq atTop (𝓝 v) :=
  (κ.isOpenEmbedding_inl.isInducing.tendsto_nhds_iff).symm

theorem firstCountableTopology [FirstCountableTopology I] :
    FirstCountableTopology κ.Space := by
  refine ⟨fun c ↦ ?_⟩
  rcases c with v | f
  · change (𝓝 (κ.inl v)).IsCountablyGenerated
    rw [← κ.isOpenEmbedding_inl.map_nhds_eq]
    infer_instance
  · change (𝓝 (κ.inr f)).IsCountablyGenerated
    refine ((κ.nhds_inr_hasBasis f).to_hasBasis (p' := fun _ : ℕ ↦ True)
      (s' := fun n ↦ κ.nbhd f (1 / (n + 1))) (fun δ hδ ↦ ?_)
      (fun n _ ↦ ⟨1 / (n + 1), by positivity, subset_rfl⟩)).isCountablyGenerated
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact ⟨n, trivial, κ.nbhd_mono f hn.le⟩

theorem denseRange_inl : DenseRange κ.inl := by
  intro c
  rcases c with v | f
  · exact subset_closure (mem_range_self (f := κ.inl) v)
  · change κ.inr f ∈ closure (range κ.inl)
    refine (mem_closure_iff_nhds_basis (κ.nhds_inr_hasBasis f)).2 fun δ hδ ↦ ?_
    obtain ⟨p, hp⟩ := κ.tail_nonempty f hδ
    exact ⟨_, mem_range_self p, κ.inl_mem_nbhd.2 hp⟩

/-! ### The closed collar at a face -/

/-- The closed collar `[0, ε) → I ⊕ F` at a face, sending `0` to the face. -/
def closedCollar (f : F) (t : Ico (0 : ℝ) (κ.radius f)) : κ.Space :=
  if h : 0 < (t : ℝ) then κ.inl (κ.chart f ⟨t, h, t.2.2⟩) else κ.inr f

theorem closedCollar_pos {f : F} (t : Ico (0 : ℝ) (κ.radius f)) (h : 0 < (t : ℝ)) :
    κ.closedCollar f t = κ.inl (κ.chart f ⟨t, h, t.2.2⟩) := by
  simp only [closedCollar, h, ↓reduceDIte]

theorem closedCollar_of_not_pos {f : F} (t : Ico (0 : ℝ) (κ.radius f)) (h : ¬ 0 < (t : ℝ)) :
    κ.closedCollar f t = κ.inr f := by
  simp only [closedCollar, h, ↓reduceDIte]

theorem closedCollar_zero (f : F) :
    κ.closedCollar f ⟨0, left_mem_Ico.2 (κ.radius_pos f)⟩ = κ.inr f :=
  κ.closedCollar_of_not_pos _ (lt_irrefl 0)

theorem closedCollar_injective (f : F) : Injective (κ.closedCollar f) := by
  intro a b hab
  by_cases ha : 0 < (a : ℝ) <;> by_cases hb : 0 < (b : ℝ)
  · rw [κ.closedCollar_pos a ha, κ.closedCollar_pos b hb] at hab
    have := (κ.chart f).injective (Subtype.ext (κ.inl_injective hab))
    exact Subtype.ext (congrArg (fun q : Ioo (0 : ℝ) (κ.radius f) ↦ (q : ℝ)) this)
  · rw [κ.closedCollar_pos a ha, κ.closedCollar_of_not_pos b hb] at hab
    exact (κ.inl_ne_inr _ _ hab).elim
  · rw [κ.closedCollar_of_not_pos a ha, κ.closedCollar_pos b hb] at hab
    exact (κ.inl_ne_inr _ _ hab.symm).elim
  · exact Subtype.ext ((le_antisymm (not_lt.1 ha) a.2.1).trans
      (le_antisymm (not_lt.1 hb) b.2.1).symm)

theorem continuous_closedCollar (f : F) : Continuous (κ.closedCollar f) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  by_cases ht : 0 < (t : ℝ)
  · let proj : Ico (0 : ℝ) (κ.radius f) → Ioo (0 : ℝ) (κ.radius f) := fun s ↦
      ⟨max (s : ℝ) ((t : ℝ) / 2), lt_max_of_lt_right (half_pos ht),
        max_lt s.2.2 ((half_lt_self ht).trans t.2.2)⟩
    have hproj : Continuous proj :=
      (continuous_subtype_val.max continuous_const).subtype_mk _
    have hcont : Continuous fun s ↦ κ.inl (κ.chart f (proj s) : I) :=
      κ.continuous_inl.comp (continuous_subtype_val.comp ((κ.chart f).continuous.comp hproj))
    refine hcont.continuousAt.congr ?_
    have hnhds : {s : Ico (0 : ℝ) (κ.radius f) | (t : ℝ) / 2 < s} ∈ 𝓝 t :=
      (isOpen_lt continuous_const continuous_subtype_val).mem_nhds (half_lt_self ht)
    filter_upwards [hnhds] with s hs
    have hs0 : 0 < (s : ℝ) := (half_pos ht).trans hs
    have hps : proj s = ⟨s, hs0, s.2.2⟩ := Subtype.ext (max_eq_left hs.le)
    rw [κ.closedCollar_pos s hs0, hps]
  · have ht0 : (t : ℝ) = 0 := le_antisymm (not_lt.1 ht) t.2.1
    change Tendsto _ _ _
    rw [κ.closedCollar_of_not_pos t ht, (κ.nhds_inr_hasBasis f).tendsto_right_iff]
    intro δ hδ
    have hnhds : {s : Ico (0 : ℝ) (κ.radius f) | (s : ℝ) < δ} ∈ 𝓝 t :=
      (isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by
        change (t : ℝ) < δ
        rw [ht0]
        exact hδ)
    filter_upwards [hnhds] with s hs
    by_cases hs0 : 0 < (s : ℝ)
    · rw [κ.closedCollar_pos s hs0]
      exact κ.inl_mem_nbhd.2 (κ.chart_mem_tail _ hs)
    · rw [κ.closedCollar_of_not_pos s hs0]
      exact mem_insert _ _

theorem isOpenMap_closedCollar (f : F) : IsOpenMap (κ.closedCollar f) := by
  intro O hO
  refine (κ.isOpen_iff).2 ⟨?_, fun g hg ↦ ?_⟩
  · let ι : Ioo (0 : ℝ) (κ.radius f) → Ico (0 : ℝ) (κ.radius f) := fun τ ↦
      ⟨τ, τ.2.1.le, τ.2.2⟩
    have hι : Continuous ι := continuous_subtype_val.subtype_mk _
    have heq : κ.inl ⁻¹' (κ.closedCollar f '' O) =
        ((↑) : κ.image f → I) '' (κ.chart f '' (ι ⁻¹' O)) := by
      ext p
      simp only [mem_preimage, mem_image]
      constructor
      · rintro ⟨s, hsO, hs⟩
        by_cases hs0 : 0 < (s : ℝ)
        · rw [κ.closedCollar_pos s hs0] at hs
          exact ⟨_, ⟨⟨s, hs0, s.2.2⟩, hsO, rfl⟩, κ.inl_injective hs⟩
        · rw [κ.closedCollar_of_not_pos s hs0] at hs
          exact (κ.inl_ne_inr _ _ hs.symm).elim
      · rintro ⟨q, ⟨τ, hτO, rfl⟩, rfl⟩
        exact ⟨ι τ, hτO, κ.closedCollar_pos (ι τ) τ.2.1⟩
    rw [heq]
    exact (κ.isOpen_image f).isOpenMap_subtype_val _ ((κ.chart f).isOpenMap _ (hO.preimage hι))
  · obtain ⟨s, hsO, hs⟩ := hg
    have hs0 : ¬ 0 < (s : ℝ) := fun h ↦
      κ.inl_ne_inr _ _ ((κ.closedCollar_pos s h).symm.trans hs)
    rw [κ.closedCollar_of_not_pos s hs0] at hs
    obtain rfl := κ.inr_injective hs
    have hs00 : (s : ℝ) = 0 := le_antisymm (not_lt.1 hs0) s.2.1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO s hsO
    refine ⟨ε, hε, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨τ, hτ, rfl⟩ := κ.mem_tail.1 hp
    refine ⟨⟨τ, τ.2.1.le, τ.2.2⟩, hball ?_, κ.closedCollar_pos _ τ.2.1⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hs00, sub_zero, abs_of_pos τ.2.1]
    exact hτ

theorem isOpenEmbedding_closedCollar (f : F) : IsOpenEmbedding (κ.closedCollar f) :=
  .of_continuous_injective_isOpenMap (κ.continuous_closedCollar f) (κ.closedCollar_injective f)
    (κ.isOpenMap_closedCollar f)

/-- Each face has a neighbourhood homeomorphic to `[0, ε)`, with `0` sent to the face. -/
theorem exists_halfLine_nbhd (f : F) :
    ∃ N ∈ 𝓝 (κ.inr f), ∃ (ε : ℝ) (hε : 0 < ε) (e : Ico (0 : ℝ) ε ≃ₜ N),
      (e ⟨0, left_mem_Ico.2 hε⟩ : κ.Space) = κ.inr f := by
  have hemb := κ.isOpenEmbedding_closedCollar f
  refine ⟨range (κ.closedCollar f), hemb.isOpen_range.mem_nhds ⟨_, κ.closedCollar_zero f⟩,
    κ.radius f, κ.radius_pos f, hemb.isEmbedding.toHomeomorph, ?_⟩
  rw [IsEmbedding.toHomeomorph_apply_coe]
  exact κ.closedCollar_zero f

/-! ### Assembly -/

/-- An interior point with an open neighbourhood embedded openly in `ℝ` has a neighbourhood in
the collar space homeomorphic to an open subset of `ℝ`. -/
theorem exists_real_nbhd
    (hloc : ∀ v : I, ∃ W : Set I, IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, IsOpenEmbedding φ) (v : I) :
    ∃ N ∈ 𝓝 (κ.inl v), ∃ V : Set ℝ, IsOpen V ∧ Nonempty (V ≃ₜ N) := by
  obtain ⟨W, hW, hvW, φ, hφ⟩ := hloc v
  exact ⟨κ.inl '' W, (κ.isOpenMap_inl W hW).mem_nhds ⟨v, hvW, rfl⟩, range φ, hφ.isOpen_range,
    ⟨hφ.isEmbedding.toHomeomorph.symm.trans
      (κ.isOpenEmbedding_inl.isEmbedding.homeomorphImage W)⟩⟩

/-- The half-line atlas on the collar space, with boundary exactly the faces. -/
theorem exists_chartedSpace
    (hloc : ∀ v : I, ∃ W : Set I, IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, IsOpenEmbedding φ) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 1) κ.Space,
      (𝓡∂ 1).boundary κ.Space = range κ.inr := by
  refine exists_chartedSpace_euclideanHalfSpace_one_boundary_eq (F := ℝ) (Module.finrank_self ℝ)
    ?_ ?_
  · rintro _ ⟨f, rfl⟩
    exact κ.exists_halfLine_nbhd f
  · intro x hx
    rcases x with v | f
    · exact κ.exists_real_nbhd hloc v
    · exact (hx ⟨f, rfl⟩).elim

variable (conv : (ℕ → I) → I ⊕ F → Prop)

/-- Sequential convergence in the collar space is `conv`, given the two identities. -/
theorem tendsto_iff_conv
    (hinl : ∀ seq v, conv seq (Sum.inl v) ↔ Tendsto seq atTop (𝓝 v))
    (hinr : ∀ seq f, conv seq (Sum.inr f) ↔ ∀ δ, 0 < δ → ∀ᶠ m in atTop, seq m ∈ κ.tail f δ)
    (seq : ℕ → I) (c : κ.Space) : Tendsto (κ.inl ∘ seq) atTop (𝓝 c) ↔ conv seq c := by
  rcases c with v | f
  · rw [hinl]
    exact κ.tendsto_inl_nhds_inl_iff seq v
  · rw [hinr]
    exact κ.tendsto_inl_nhds_inr_iff seq f

/-- Uniqueness of `conv`-limits makes the collar space Hausdorff. -/
theorem t2Space [FirstCountableTopology I]
    (htc : ∀ (seq : ℕ → I) (c : κ.Space), Tendsto (κ.inl ∘ seq) atTop (𝓝 c) ↔ conv seq c)
    (huniq : ∀ seq c c', conv seq c → conv seq c' → c = c') : T2Space κ.Space := by
  have := κ.firstCountableTopology
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy ↦ ?_
  by_contra hdis
  have hrange : range κ.inl ∈ 𝓝 x ⊓ 𝓝 y := by
    rcases x with v | f
    · exact mem_inf_of_left (κ.isOpenEmbedding_inl.isOpen_range.mem_nhds (mem_range_self v))
    · rcases y with w | g
      · exact mem_inf_of_right (κ.isOpenEmbedding_inl.isOpen_range.mem_nhds (mem_range_self w))
      · have hfg : f ≠ g := fun h ↦ hxy (by rw [h])
        refine mem_inf_of_inter ((κ.nhds_inr_hasBasis f).mem_of_mem one_pos)
          ((κ.nhds_inr_hasBasis g).mem_of_mem one_pos) ?_
        rintro (p | h) ⟨h1, h2⟩
        · exact mem_range_self p
        · exact (hfg ((κ.inr_mem_nbhd_iff.1 h1).symm.trans (κ.inr_mem_nbhd_iff.1 h2))).elim
  have : (𝓝 x ⊓ 𝓝 y).NeBot := ⟨fun h ↦ hdis (disjoint_iff.2 h)⟩
  obtain ⟨z, hz⟩ := exists_seq_tendsto (𝓝 x ⊓ 𝓝 y)
  have hev : ∀ᶠ m in atTop, z m ∈ range κ.inl := hz hrange
  obtain ⟨_, v₀, -⟩ := hev.exists
  let s : ℕ → I := fun m ↦ Sum.elim id (fun _ ↦ v₀) (z m)
  have hs : z =ᶠ[atTop] κ.inl ∘ s := hev.mono fun m ⟨v, hv⟩ ↦ by
    change z m = κ.inl (Sum.elim id (fun _ ↦ v₀) (z m))
    rw [← hv]
    rfl
  have h1 := (htc s x).1 ((hz.mono_right inf_le_left).congr' hs)
  have h2 := (htc s y).1 ((hz.mono_right inf_le_right).congr' hs)
  exact hxy (huniq s x y h1 h2)

/-- Sequential compactness of the interior up to `conv`, and finiteness of the faces, give
sequential compactness of the collar space. -/
theorem seqCompactSpace [Finite F]
    (htc : ∀ (seq : ℕ → I) (c : κ.Space), Tendsto (κ.inl ∘ seq) atTop (𝓝 c) ↔ conv seq c)
    (hseq : ∀ seq : ℕ → I, ∃ (sub : ℕ → ℕ) (c : I ⊕ F), StrictMono sub ∧ conv (seq ∘ sub) c) :
    SeqCompactSpace κ.Space := by
  refine ⟨fun z _ ↦ ?_⟩
  by_cases hfreq : ∃ᶠ m in atTop, z m ∈ range κ.inr
  · have hf : ∃ f, ∃ᶠ m in atTop, z m = κ.inr f := by
      by_contra hne
      push Not at hne
      have hall : ∀ᶠ m in atTop, ∀ f, z m ≠ κ.inr f := eventually_all.2 hne
      obtain ⟨m, ⟨f, hf⟩, hm⟩ := (hfreq.and_eventually hall).exists
      exact hm f hf.symm
    obtain ⟨f, hf⟩ := hf
    obtain ⟨φ, hφ, hφf⟩ := extraction_of_frequently_atTop hf
    refine ⟨κ.inr f, mem_univ _, φ, hφ, ?_⟩
    have : z ∘ φ = fun _ ↦ κ.inr f := funext hφf
    rw [this]
    exact tendsto_const_nhds
  · rw [not_frequently] at hfreq
    obtain ⟨N, hN⟩ := eventually_atTop.1 hfreq
    have hl : ∀ m, N ≤ m → ∃ v, z m = κ.inl v := by
      intro m hm
      rcases hzm : z m with v | f
      · exact ⟨v, rfl⟩
      · exact (hN m hm ⟨f, hzm.symm⟩).elim
    obtain ⟨v₀, -⟩ := hl N le_rfl
    let s : ℕ → I := fun m ↦ Sum.elim id (fun _ ↦ v₀) (z (m + N))
    have hs : ∀ m, κ.inl (s m) = z (m + N) := by
      intro m
      obtain ⟨v, hv⟩ := hl (m + N) (Nat.le_add_left N m)
      change κ.inl (Sum.elim id (fun _ ↦ v₀) (z (m + N))) = z (m + N)
      rw [hv]
      rfl
    obtain ⟨sub, c, hsub, hc⟩ := hseq s
    refine ⟨c, mem_univ _, fun k ↦ sub k + N, fun a b hab ↦ by simpa using hsub hab, ?_⟩
    have hlim := (htc (s ∘ sub) c).2 hc
    have hfun : κ.inl ∘ (s ∘ sub) = z ∘ fun k ↦ sub k + N := funext fun k ↦ hs (sub k)
    rwa [hfun] at hlim

/-- A Lindelöf interior and finitely many faces make a sequentially compact collar space
compact. -/
theorem compactSpace [LindelofSpace I] [Finite F] [SeqCompactSpace κ.Space] :
    CompactSpace κ.Space := by
  have : LindelofSpace κ.Space := ⟨by
    have huniv : range κ.inl ∪ range κ.inr = (univ : Set κ.Space) := range_inl_union_range_inr
    rw [← huniv]
    exact (isLindelof_range κ.continuous_inl).union (finite_range κ.inr).isLindelof⟩
  exact LindelofSpace.compactSpace

/-- A space locally embedded openly in `ℝ` is first countable. -/
theorem firstCountable_of_locallyReal
    (hloc : ∀ v : I, ∃ W : Set I, IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, IsOpenEmbedding φ) :
    FirstCountableTopology I := by
  refine ⟨fun v ↦ ?_⟩
  obtain ⟨W, hW, hvW, φ, hφ⟩ := hloc v
  rw [← hW.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨v, hvW⟩, hφ.isInducing.nhds_eq_comap]
  infer_instance

/-- **G4-A, the collar assembly.** Collars at finitely many faces, the interior and face
identities for `conv`, uniqueness of `conv`-limits, sequential compactness of the interior up
to `conv`, and a Lindelöf interior locally embedded in `ℝ` give a compact Hausdorff first
countable half-line manifold on `I ⊕ F` with open dense interior, boundary the faces, and
interior sequential convergence equal to `conv`. These are exactly the topological clauses of
`NativeInterface.V2.CompactificationAcceptance`. -/
theorem exists_compactification [Finite F] [LindelofSpace I]
    (hloc : ∀ v : I, ∃ W : Set I, IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, IsOpenEmbedding φ)
    (hinl : ∀ seq v, conv seq (Sum.inl v) ↔ Tendsto seq atTop (𝓝 v))
    (hinr : ∀ seq f, conv seq (Sum.inr f) ↔ ∀ δ, 0 < δ → ∀ᶠ m in atTop, seq m ∈ κ.tail f δ)
    (huniq : ∀ seq c c', conv seq c → conv seq c' → c = c')
    (hseq : ∀ seq : ℕ → I, ∃ (sub : ℕ → ℕ) (c : I ⊕ F), StrictMono sub ∧ conv (seq ∘ sub) c) :
    ∃ top : TopologicalSpace (I ⊕ F), letI := top
      ∃ charts : ChartedSpace (EuclideanHalfSpace 1) (I ⊕ F), letI := charts
        CompactSpace (I ⊕ F) ∧ T2Space (I ⊕ F) ∧ FirstCountableTopology (I ⊕ F) ∧
        IsOpenEmbedding (Sum.inl : I → I ⊕ F) ∧ DenseRange (Sum.inl : I → I ⊕ F) ∧
        (𝓡∂ 1).boundary (I ⊕ F) = range (Sum.inr : F → I ⊕ F) ∧
        ∀ (seq : ℕ → I) (c : I ⊕ F), Tendsto (Sum.inl ∘ seq) atTop (𝓝 c) ↔ conv seq c := by
  have : FirstCountableTopology I := firstCountable_of_locallyReal hloc
  have htc := κ.tendsto_iff_conv conv hinl hinr
  have := κ.seqCompactSpace conv htc hseq
  obtain ⟨charts, hb⟩ := κ.exists_chartedSpace hloc
  exact ⟨κ.topology, charts, κ.compactSpace, κ.t2Space conv htc huniq,
    κ.firstCountableTopology, κ.isOpenEmbedding_inl, κ.denseRange_inl, hb, htc⟩

end FaceCollars

/-! ### Locally real subspaces

`Floer.FloerGeometry.OneDimensionalPolygons` is the subtype of points of a class fibre with a
neighbourhood homeomorphic to an open subset of `ℝ`. Its points have open neighbourhoods
embedded openly in `ℝ`, which is the local-model hypothesis of `exists_compactification`. -/

section LocallyReal

variable {Y : Type*} [TopologicalSpace Y]

/-- The interior of a neighbourhood homeomorphic to an open subset of `ℝ` embeds openly. -/
theorem isOpenEmbedding_interior_of_homeomorph {U : Set Y} {V : Set ℝ} (hV : IsOpen V)
    (h : U ≃ₜ V) :
    IsOpenEmbedding fun p : interior U ↦ (h (inclusion interior_subset p) : ℝ) :=
  hV.isOpenEmbedding_subtypeVal.comp (h.isOpenEmbedding.comp
    (IsOpenEmbedding.inclusion interior_subset (isOpen_interior.preimage continuous_subtype_val)))

/-- Points of the interior of such a neighbourhood are themselves locally real. -/
theorem locallyReal_of_mem_interior {U : Set Y} {V : Set ℝ} (hV : IsOpen V) (h : U ≃ₜ V)
    {y : Y} (hy : y ∈ interior U) :
    ∃ U' : Set Y, U' ∈ 𝓝 y ∧ ∃ V' : Set ℝ, IsOpen V' ∧ Nonempty (U' ≃ₜ V') :=
  ⟨interior U, isOpen_interior.mem_nhds hy, _,
    (isOpenEmbedding_interior_of_homeomorph hV h).isOpen_range,
    ⟨(isOpenEmbedding_interior_of_homeomorph hV h).isEmbedding.toHomeomorph⟩⟩

/-- The locally real points form an open set. -/
theorem isOpen_setOf_locallyReal :
    IsOpen {y : Y | ∃ U : Set Y, U ∈ 𝓝 y ∧ ∃ V : Set ℝ, IsOpen V ∧ Nonempty (U ≃ₜ V)} := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  obtain ⟨U, hU, V, hV, ⟨h⟩⟩ := hy
  exact mem_of_superset (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU))
    fun y' hy' ↦ locallyReal_of_mem_interior hV h hy'

/-- Every locally real point has, inside the locally real subspace, an open neighbourhood with
an open embedding into `ℝ`. -/
theorem exists_isOpenEmbedding_real_of_locallyReal
    (v : {y : Y // ∃ U : Set Y, U ∈ 𝓝 y ∧ ∃ V : Set ℝ, IsOpen V ∧ Nonempty (U ≃ₜ V)}) :
    ∃ W : Set {y : Y // ∃ U : Set Y, U ∈ 𝓝 y ∧ ∃ V : Set ℝ, IsOpen V ∧ Nonempty (U ≃ₜ V)},
      IsOpen W ∧ v ∈ W ∧ ∃ φ : W → ℝ, IsOpenEmbedding φ := by
  obtain ⟨U, hU, V, hV, ⟨h⟩⟩ := v.2
  have hval : IsOpenEmbedding (Subtype.val : {y : Y // ∃ U : Set Y, U ∈ 𝓝 y ∧
      ∃ V : Set ℝ, IsOpen V ∧ Nonempty (U ≃ₜ V)} → Y) :=
    isOpen_setOf_locallyReal.isOpenEmbedding_subtypeVal
  exact ⟨Subtype.val ⁻¹' interior U, isOpen_interior.preimage continuous_subtype_val,
    mem_interior_iff_mem_nhds.2 hU, _,
    (isOpenEmbedding_interior_of_homeomorph hV h).comp (hval.restrictPreimage (interior U))⟩

end LocallyReal

end JainFirst.Unconditional.Gluing
