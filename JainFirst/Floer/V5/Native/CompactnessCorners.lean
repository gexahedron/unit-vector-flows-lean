module

public import JainFirst.Floer.V5.Native.CompactnessEnergy
public import JainFirst.StripLevelsConfinement
public import JainFirst.StripLevelsMatching
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5_1.Geometry
import all JainFirst.Floer.V5.TreedDisks
import all JainFirst.Floer.Polygon
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The actual transverse corners of native trees

Continuous native disc maps converge uniformly along their specified ends to
their marked values. The native incidence equations identify external mixed
marks with the actual intersection generators. This is a C0 result, with no
exponential or derivative estimate asserted.

The whole-neck theorem is stated for intersection points, rather than chord
paths. Its small-slice and separation premises are explicit. These statements
contribute to `native_compactness`; they do not assert extraction of a building.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace JainFirst.Floer.V5_1.NativeCompactness

open V5

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E)) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (F : FlowData (V := V) (E := E))

private theorem eventually_halfStrip (out : Bool) :
    ∀ᶠ s : ℝ in endFilter out, ∀ t ∈ Icc (0 : ℝ) 1,
      (s, t) ∈ endHalfStrip out := by
  cases out with
  | false =>
    exact (eventually_ge_atTop (0 : ℝ)).mono fun _ hs _ ht ↦ ⟨hs, ht⟩
  | true =>
    exact (eventually_le_atBot (0 : ℝ)).mono fun _ hs _ ht ↦ ⟨hs, ht⟩

/-- A long tail of a specified end still contains a relative neighborhood of its
puncture. The discarded finite core has compact image disjoint from that puncture. -/
theorem end_tail_mem_nhdsWithin {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    (e : StripLikeEnd d i) (R : ℝ) :
    e.toFun '' {a | a ∈ endHalfStrip (decide (i = 0)) ∧ R < |a.1|} ∈
      𝓝[d.surface] (d.puncture i) := by
  let S := endHalfStrip (decide (i = 0)) ∩
    (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)
  have hclosed : IsClosed (endHalfStrip (decide (i = 0))) := by
    cases h : decide (i = 0) with
    | false => exact isClosed_Ici.prod isClosed_Icc
    | true => exact isClosed_Iic.prod isClosed_Icc
  have hS : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_left hclosed
  have himage : IsCompact (e.toFun '' S) :=
    hS.image_of_continuousOn (e.smooth.continuousOn.mono inter_subset_left)
  have hnot : d.puncture i ∉ e.toFun '' S := by
    rintro ⟨a, ha, heq⟩
    exact (e.mapsTo_surface ha.1).2 ⟨i, heq.symm⟩
  have hcompl : (e.toFun '' S)ᶜ ∈ 𝓝[d.surface] (d.puncture i) :=
    mem_nhdsWithin_of_mem_nhds (himage.isClosed.isOpen_compl.mem_nhds hnot)
  filter_upwards [e.neighborhood, hcompl] with w hw haway
  obtain ⟨a, ha, rfl⟩ := hw
  refine ⟨a, ⟨ha, ?_⟩, rfl⟩
  by_contra! hsmall
  exact haway ⟨a, ⟨ha, abs_le.mp hsmall, ha.2⟩, rfl⟩

private theorem compact_support_of_boundary_neighborhoods {Z : Set ℂ}
    (hZ : ∀ z ∈ discBoundary, Z ∈ 𝓝[openDisc] z) :
    ∃ C : Set ℂ, IsCompact C ∧ C ⊆ openDisc ∧ openDisc \ C ⊆ Z := by
  have hN (z : discBoundary) : ∃ N : Set ℂ,
      IsOpen N ∧ z.val ∈ N ∧ N ∩ openDisc ⊆ Z := by
    obtain ⟨U, hU, hUZ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hZ z z.property)
    obtain ⟨N, hNU, hNo, hzN⟩ := _root_.mem_nhds_iff.1 hU
    exact ⟨N, hNo, hzN, fun w hw ↦ hUZ ⟨hNU hw.1, hw.2⟩⟩
  choose N hNo hzN hNZ using hN
  let U := ⋃ z : discBoundary, N z
  have hU : IsOpen U := isOpen_iUnion hNo
  refine ⟨closedDisc \ U, (isCompact_closedBall (0 : ℂ) 1).diff hU, ?_, ?_⟩
  · intro z hz
    have hle : ‖z‖ ≤ 1 := by simpa only [closedDisc, mem_closedBall, dist_zero_right] using hz.1
    have hne : ‖z‖ ≠ 1 := by
      intro heq
      have hb : z ∈ discBoundary := mem_sphere_zero_iff_norm.2 heq
      exact hz.2 (mem_iUnion.2 ⟨⟨z, hb⟩, hzN ⟨z, hb⟩⟩)
    simpa only [openDisc, mem_ball, dist_zero_right] using lt_of_le_of_ne hle hne
  · intro w hw
    have hwU : w ∈ U := by
      by_contra h
      exact hw.2 ⟨ball_subset_closedBall hw.1, h⟩
    obtain ⟨z, hz⟩ := mem_iUnion.1 hwU
    exact hNZ z ⟨hz, hw.1⟩

/-- V5.1's actual collar and end-support predicate gives compact support strictly
inside every component. No uniform collar width or support radius is assumed. -/
theorem component_compactSupport_of_interiorSupported (h : InteriorSupported D K)
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) :
    ∃ C : Set ℂ, IsCompact C ∧ C ⊆ openDisc ∧
      ∀ w ∈ openDisc, w ∉ C → ∀ p,
        K.realPart n X d w p = 0 ∧ K.imagPart n X d w p = 0 := by
  let Z := {w | ∀ p, K.realPart n X d w p = 0 ∧ K.imagPart n X d w p = 0}
  have hZ : ∀ z ∈ discBoundary, Z ∈ 𝓝[openDisc] z := by
    intro z hz
    by_cases hp : z ∈ range d.puncture
    · obtain ⟨i, rfl⟩ := hp
      obtain ⟨R, _, hR⟩ := h.2.1 n X d i
      have htail := end_tail_mem_nhdsWithin d i (D.polygon n X d |>.endChart i) R
      have htail' := (nhdsWithin_mono (d.puncture i) (openDisc_subset_surface d)) htail
      filter_upwards [htail'] with w hw
      obtain ⟨⟨s, t⟩, ⟨hst, hlarge⟩, rfl⟩ := hw
      exact hR s t hst hlarge
    · have hs : z ∈ d.surface ∩ discBoundary := ⟨⟨sphere_subset_closedBall hz, hp⟩, hz⟩
      obtain ⟨U, hU, hzero⟩ := h.1 n X d z hs
      exact mem_of_superset ((nhdsWithin_mono z (openDisc_subset_surface d)) hU) hzero
  obtain ⟨C, hC, hCsub, hCZ⟩ := compact_support_of_boundary_neighborhoods hZ
  exact ⟨C, hC, hCsub, fun w hw hc ↦ hCZ ⟨hw, hc⟩⟩

/-- A continuous native disc has the uniform intersection-point limit at every end.
No asymptotic-convergence hypothesis is added to the native configuration. -/
theorem component_tendstoUniformly_corner {n : ℕ} (d : PolygonDomain n)
    (i : Fin (n + 1)) (e : StripLikeEnd d i)
    (u : C(closedDisc, Dart E → UnitSphere)) :
    TendstoUniformlyOn (fun s (t : ChordInterval) ↦
      closedExtension u (e.toFun (s, t)))
      (fun _ ↦ u ⟨d.puncture i, sphere_subset_closedBall
        (d.puncture_mem_discBoundary i)⟩) (endFilter (decide (i = 0))) univ := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let : CompactSpace closedDisc :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous u.continuous) ε hε
  have he := (Metric.tendstoUniformlyOn_iff.1 e.tendsTo_puncture) δ hδ
  filter_upwards [he, eventually_halfStrip (decide (i = 0))] with s hs hhalf
  intro t _
  have hm := (e.mapsTo_surface (hhalf t t.property)).1
  have hdist : dist
      (⟨d.puncture i, sphere_subset_closedBall (d.puncture_mem_discBoundary i)⟩ : closedDisc)
      ⟨e.toFun (s, t), hm⟩ < δ :=
    hs t t.property
  simpa only [closedExtension, dite_eq_left hm] using hclose hdist

/-- At a mixed output the marked value is the literal external intersection generator. -/
theorem output_mark_eq_generator {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreeConfiguration D K φ F X x z)
    (hmixed : V2.decoration (X 0) ≠ V2.decoration (X (Fin.last n))) :
    u.val.mark ⟨0, 0⟩ = generatorPoint G φ g D.morse z := by
  rcases u.property with ⟨_, _, _, _, _, _, _, _, hroot, _⟩
  dsimp only at hroot
  exact hroot.2.1.symm.trans ((hroot.2.2 1 (by norm_num)).2 hmixed)

/-- At a mixed input the marked value is the literal external intersection generator. -/
theorem input_mark_eq_generator {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreeConfiguration D K φ F X x z) (k : Fin n)
    (hmixed : V2.decoration (X k.castSucc) ≠ V2.decoration (X k.succ)) :
    u.val.mark ⟨(u.val.shape.leaf k).1, (u.val.shape.leaf k).2.succ⟩ =
      generatorPoint G φ g D.morse (x k) := by
  rcases u.property with ⟨_, _, _, _, _, _, _, _, _, hleaf⟩
  have h := hleaf k
  dsimp only at h
  exact h.1.symm.trans ((h.2.2 0 (by norm_num)).2 hmixed)

/-- The actual outgoing native component converges uniformly to its mixed generator. -/
theorem output_tendstoUniformly_generator {n : ℕ}
    {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : TreeConfiguration D K φ F X x z)
    (hmixed : V2.decoration (X 0) ≠ V2.decoration (X (Fin.last n))) :
    TendstoUniformlyOn (fun s (t : ChordInterval) ↦
      closedExtension (u.val.map 0)
        (((polygonData D K _ (X ∘ u.val.shape.position 0) (u.val.domain 0)).endChart 0).toFun
          (s, t)))
      (fun _ ↦ generatorPoint G φ g D.morse z) atBot univ := by
  have h := component_tendstoUniformly_corner (u.val.domain 0) 0
    ((polygonData D K _ (X ∘ u.val.shape.position 0) (u.val.domain 0)).endChart 0)
    (u.val.map 0)
  change TendstoUniformlyOn _ (fun _ ↦ u.val.mark ⟨0, 0⟩) atBot univ at h
  rwa [output_mark_eq_generator D K φ F u hmixed] at h

/-- Whole-neck confinement near a transverse intersection has no chord correction.
The slice-smallness premise is the remaining analytic input; the neck length is arbitrary. -/
theorem whole_neck_near_intersection {M C : Type*} [MetricSpace M]
    (u : C(ℝ × ChordInterval, M)) (point : C → M) {c₀ : C} {a b ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ c, c ≠ c₀ → 3 * ε ≤ dist (point c₀) (point c))
    (hstart : ∀ t, dist (u (a, t)) (point c₀) < ε)
    (hnear : ∀ s ∈ Icc a b, ∃ c, ∀ t, dist (u (s, t)) (point c) < ε) :
    ∀ s ∈ Icc a b, ∀ t, dist (u (s, t)) (point c₀) < ε := by
  let p : C → C(ChordInterval, M) := fun c ↦ ContinuousMap.const _ (point c)
  apply StripCompactness.whole_neck_near_one_chord (x := p) hε
    u.curry.continuous.continuousOn
  · intro c hc
    exact (hsep c hc).trans (ContinuousMap.dist_apply_le_dist
      (f := p c₀) (g := p c) (0 : ChordInterval))
  · exact hstart
  · exact hnear

/-- Vanishing neck oscillation identifies the two limiting transverse intersection points. -/
theorem intersection_eq_of_neck_oscillation {M : Type*} [MetricSpace M]
    {left right : ℕ → M} {p q : M}
    (hleft : Tendsto left atTop (𝓝 p)) (hright : Tendsto right atTop (𝓝 q))
    (hosc : Tendsto (fun n ↦ dist (left n) (right n)) atTop (𝓝 0)) : p = q :=
  tendsto_nhds_unique (hleft.congr_dist hosc) hright

end JainFirst.Floer.V5_1.NativeCompactness
