module

public import JainFirst.StripGluingChartBounds
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform chord tubes inside a boundary chart

A smooth coordinate chord in a prescribed smooth boundary chart gives a smooth
time-dependent tube and an exact inverse reading. Compactness of the time interval
constructs a positive radius valid for every time, and flattened endpoint boundaries
are preserved exactly. No tube radius or inverse identity is assumed as data.

The construction requires one chart covering the chord and its endpoint boundary
images. Constructing such adapted charts from native Hamiltonian chord geometry is
not asserted here.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripGluing

variable {V M : Type*} [NormedAddCommGroup V] [TopologicalSpace M]

/-- The open domain of the tube: adding the coordinate displacement stays in the chart. -/
def chordTubeDomain (ψ : OpenPartialHomeomorph M V) (a : ℝ → V) : Set (ℝ × V) :=
  {q | a q.1 + q.2 ∈ ψ.target}

/-- The actual manifold-valued tube around a moving coordinate chord. -/
def chordTubeMap (ψ : OpenPartialHomeomorph M V) (a : ℝ → V) (q : ℝ × V) : M :=
  ψ.symm (a q.1 + q.2)

/-- The displacement reading inverse to the chord tube at a fixed time. -/
def chordTubeRead (ψ : OpenPartialHomeomorph M V) (a : ℝ → V) (t : ℝ) (m : M) : V :=
  ψ m - a t

/-- The tube domain is open for a continuous coordinate chord. -/
theorem isOpen_chordTubeDomain (ψ : OpenPartialHomeomorph M V) {a : ℝ → V}
    (ha : Continuous a) : IsOpen (chordTubeDomain ψ a) :=
  ψ.open_target.preimage ((ha.comp continuous_fst).add continuous_snd)

/-- Every point in the tube domain maps back to the actual chart source. -/
theorem chordTubeMap_mem_source (ψ : OpenPartialHomeomorph M V) (a : ℝ → V)
    {q : ℝ × V} (hq : q ∈ chordTubeDomain ψ a) : chordTubeMap ψ a q ∈ ψ.source :=
  ψ.map_target hq

/-- Reading the displacement of the tube map returns the original vector. -/
theorem chordTubeRead_map (ψ : OpenPartialHomeomorph M V) (a : ℝ → V)
    {q : ℝ × V} (hq : q ∈ chordTubeDomain ψ a) :
    chordTubeRead ψ a q.1 (chordTubeMap ψ a q) = q.2 := by
  change ψ (ψ.symm (a q.1 + q.2)) - a q.1 = q.2
  rw [ψ.right_inv hq]
  abel

/-- The inverse displacement always lies in the tube domain over a point in the source. -/
theorem chordTubeRead_mem_domain (ψ : OpenPartialHomeomorph M V) (a : ℝ → V)
    (t : ℝ) {m : M} (hm : m ∈ ψ.source) :
    (t, chordTubeRead ψ a t m) ∈ chordTubeDomain ψ a := by
  change a t + (ψ m - a t) ∈ ψ.target
  rw [show a t + (ψ m - a t) = ψ m by abel]
  exact ψ.map_source hm

/-- Reconstructing a point from its displacement returns the same manifold point. -/
theorem chordTubeMap_read (ψ : OpenPartialHomeomorph M V) (a : ℝ → V)
    (t : ℝ) {m : M} (hm : m ∈ ψ.source) :
    chordTubeMap ψ a (t, chordTubeRead ψ a t m) = m := by
  change ψ.symm (a t + (ψ m - a t)) = m
  rw [show a t + (ψ m - a t) = ψ m by abel, ψ.left_inv hm]

/-- The zero section of the tube is the actual chord whenever its chart coordinates are `a`.
-/
theorem chordTubeMap_zero (ψ : OpenPartialHomeomorph M V) (a : ℝ → V)
    {x : ℝ → M} {t : ℝ} (hx : x t ∈ ψ.source) (ha : ψ (x t) = a t) :
    chordTubeMap ψ a (t, 0) = x t := by
  change ψ.symm (a t + 0) = x t
  rw [add_zero, ← ha, ψ.left_inv hx]

/-- Compactness constructs one positive tube radius for the entire closed chord interval.
The radius includes its closed fibre balls, which is useful for subsequent norm bounds. -/
theorem exists_uniform_chordTube_radius (ψ : OpenPartialHomeomorph M V) {a : ℝ → V}
    (ha : ContinuousOn a (Icc 0 1)) (hmap : MapsTo a (Icc 0 1) ψ.target) :
    ∃ r > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : V) r,
      (t, y) ∈ chordTubeDomain ψ a := by
  obtain ⟨r, hr, hball⟩ := (isCompact_Icc.image_of_continuousOn ha)
    |>.exists_cthickening_subset_open ψ.open_target (by rintro _ ⟨t, ht, rfl⟩; exact hmap ht)
  refine ⟨r, hr, fun t ht y hy ↦ hball ?_⟩
  apply mem_cthickening_of_dist_le (a t + y) (a t) r (a '' Icc 0 1) ⟨t, ht, rfl⟩
  simpa only [mem_closedBall, dist_zero_right, dist_eq_norm, add_sub_cancel_left, sub_zero] using hy

/-- An endpoint boundary flattened by the chart is preserved precisely by tube vectors
in its fixed real plane. This is an equivalence, including the inverse direction. -/
theorem chordTubeMap_mem_boundary_iff [NormedSpace ℝ V] (ψ : OpenPartialHomeomorph M V) (a : ℝ → V)
    (L : Set M) (P : Submodule ℝ V) (hflat : ψ.IsImage L (P : Set V))
    {t : ℝ} (ha : a t ∈ P) {y : V} (hy : (t, y) ∈ chordTubeDomain ψ a) :
    chordTubeMap ψ a (t, y) ∈ L ↔ y ∈ P := by
  rw [← hflat (chordTubeMap_mem_source ψ a hy)]
  change ψ (ψ.symm (a t + y)) ∈ P ↔ y ∈ P
  rw [ψ.right_inv hy]
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using P.sub_mem h ha
  · exact P.add_mem ha

section Smooth

variable [NormedSpace ℝ V]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]

/-- A smooth coordinate chord gives a smooth tube on its constructed open domain. -/
theorem contMDiffOn_chordTubeMap
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {a : ℝ → V} (ha : ContDiff ℝ ∞ a) :
    ContMDiffOn 𝓘(ℝ, ℝ × V) I ∞ (chordTubeMap ψ.toOpenPartialHomeomorph a)
      (chordTubeDomain ψ.toOpenPartialHomeomorph a) :=
  ψ.symm.contMDiffOn.comp
    (((ha.comp contDiff_fst).add contDiff_snd).contMDiff.contMDiffOn) (fun _ hq ↦ hq)

/-- The inverse reading is smooth jointly in the time and the manifold point. -/
theorem contMDiffOn_chordTubeRead
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {a : ℝ → V} (ha : ContDiff ℝ ∞ a) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞
      (fun q : ℝ × M ↦ chordTubeRead ψ.toOpenPartialHomeomorph a q.1 q.2)
      (univ ×ˢ ψ.source) := by
  have hψ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, V) ∞
      (fun q : ℝ × M ↦ ψ q.2) (univ ×ˢ ψ.source) :=
    ψ.contMDiffOn.comp contMDiff_snd.contMDiffOn (fun _ hq ↦ hq.2)
  apply (hψ.sub (ha.contMDiff.comp contMDiff_fst).contMDiffOn).congr
  intro q _
  simp only [chordTubeRead, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph, comp_apply]

end Smooth

end JainFirst.StripGluing
