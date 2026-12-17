module

public import JainFirst.Floer.StripCore
public import JainFirst.Floer.StripParameterInverse
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Perturbation windows for compactified strips

The full time-target trace of a compactified strip is compact, including both
asymptotic chords. Avoidance on one time slice therefore gives an open
perturbation window in time and target. For a continuous involution the window
can be chosen disjoint from its companion; the companion misses the whole
strip trace. These statements use the actual native strip maps and require no
rate of convergence at the ends.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

section Topology

variable {M : Type*} [TopologicalSpace M]

/-- The compactified strip image, with the time coordinate retained. -/
def compactTimeTargetTrace (u : C(ChordInterval × ChordInterval, M)) : Set (ℝ × M) :=
  range (fun z : ChordInterval × ChordInterval ↦ ((z.2 : ℝ), u z))

/-- Both asymptotic chord graphs belong to this compact trace. -/
theorem isCompact_compactTimeTargetTrace (u : C(ChordInterval × ChordInterval, M)) :
    IsCompact (compactTimeTargetTrace u) :=
  isCompact_range ((continuous_subtype_val.comp continuous_snd).prodMk u.continuous)

/-- At a prescribed time the complete trace is exactly the compactified slice. -/
theorem mem_compactTimeTargetTrace_iff (u : C(ChordInterval × ChordInterval, M))
    (t : ChordInterval) (p : M) :
    ((t : ℝ), p) ∈ compactTimeTargetTrace u ↔ ∃ s : ChordInterval, u (s, t) = p := by
  constructor
  · rintro ⟨⟨s, t'⟩, h⟩
    have ht : t' = t := Subtype.ext (congrArg Prod.fst h)
    subst t'
    exact ⟨s, congrArg Prod.snd h⟩
  · rintro ⟨s, hs⟩
    exact ⟨(s, t), Prod.ext rfl hs⟩

/-- The points of one compactified strip avoiding the entire corresponding
slice of another strip form an open set. -/
theorem isOpen_no_compactSlice_partner [T2Space M] (u v : C(ChordInterval × ChordInterval, M)) :
    IsOpen {z : ChordInterval × ChordInterval | ∀ s : ChordInterval, u z ≠ v (s, z.2)} := by
  have h := (isCompact_compactTimeTargetTrace v).isClosed.isOpen_compl.preimage
    ((continuous_subtype_val.comp continuous_snd).prodMk u.continuous)
  convert h using 1
  ext z
  change (∀ s : ChordInterval, u z ≠ v (s, z.2)) ↔
    ¬ ((z.2 : ℝ), u z) ∈ compactTimeTargetTrace v
  rw [mem_compactTimeTargetTrace_iff]
  simp only [not_exists]
  exact forall_congr' fun s ↦ ne_comm

/-- A compactified slice is exhausted by the finite strip coordinates and
its two endpoints. -/
theorem compactSlice_avoided_of_finite_and_ends
    (u : C(ChordInterval × ChordInterval, M)) (t : ChordInterval) (p : M)
    (hfinite : ∀ s : ℝ, p ≠ u (stripParameter s, t))
    (hstart : p ≠ u (chordStart, t)) (hfinish : p ≠ u (chordFinish, t)) :
    ∀ r : ChordInterval, p ≠ u (r, t) := by
  intro r
  by_cases h₀ : r = chordStart
  · simpa only [h₀] using hstart
  by_cases h₁ : r = chordFinish
  · simpa only [h₁] using hfinish
  have hr : (r : ℝ) ∈ Ioo 0 1 := by
    constructor
    · exact lt_of_le_of_ne r.property.1 (fun h ↦ h₀ (Subtype.ext h.symm))
    · exact lt_of_le_of_ne r.property.2 (fun h ↦ h₁ (Subtype.ext h))
  simpa only [V4.stripParameter_finiteStripParameter r hr] using
    hfinite (V4.finiteStripParameter r)

/-- A free point of a continuous involution has an open neighborhood disjoint
from its companion, with both neighborhoods outside a prescribed invariant
closed set. -/
theorem exists_disjoint_involution_neighborhood [T2Space M] (ρ : C(M, M))
    (hρ : Involutive ρ) (K : Set M) (hK : IsClosed K)
    (hKρ : ∀ x, ρ x ∈ K ↔ x ∈ K) {p : M} (hpK : p ∉ K) (hp : p ≠ ρ p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ Kᶜ ∧
      IsOpen (ρ '' U) ∧ ρ '' U ⊆ Kᶜ ∧ Disjoint U (ρ '' U) := by
  obtain ⟨V, W, hV, hW, hpV, hρpW, hVW⟩ := t2_separation hp
  let U := V ∩ ρ ⁻¹' W ∩ Kᶜ
  have hU : IsOpen U := (hV.inter (hW.preimage ρ.continuous)).inter hK.isOpen_compl
  have hUK : U ⊆ Kᶜ := inter_subset_right
  have hρU : IsOpen (ρ '' U) := by
    rw [hρ.image_eq_preimage_symm]
    exact hU.preimage ρ.continuous
  refine ⟨U, hU, ⟨⟨hpV, hρpW⟩, hpK⟩, hUK, hρU, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ hmem
    exact hx.2 ((hKρ x).mp hmem)
  · apply hVW.mono (inter_subset_left.trans inter_subset_left)
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1.2

/-- A point avoiding the whole compactified involution slice has a product
window. Its involution companion misses the whole strip for every time in the
window; both target windows avoid the fixed model region. -/
theorem exists_paired_compactStrip_window [T2Space M]
    (u : C(ChordInterval × ChordInterval, M)) (ρ : C(M, M)) (hρ : Involutive ρ)
    (K : Set M) (hK : IsClosed K) (hKρ : ∀ x, ρ x ∈ K ↔ x ∈ K)
    (s t : ChordInterval) (ht : (t : ℝ) ∈ Ioo 0 1) (hpK : u (s, t) ∉ K)
    (havoid : ∀ r : ChordInterval, u (s, t) ≠ ρ (u (r, t))) :
    ∃ T : Set ℝ, ∃ U : Set M,
      IsOpen T ∧ IsOpen U ∧ (t : ℝ) ∈ T ∧ u (s, t) ∈ U ∧
      T ⊆ Ioo 0 1 ∧ U ⊆ Kᶜ ∧ IsOpen (ρ '' U) ∧ ρ '' U ⊆ Kᶜ ∧
      Disjoint U (ρ '' U) ∧
      ∀ q : ChordInterval, (q : ℝ) ∈ T → ∀ r : ChordInterval,
        ρ (u (r, q)) ∉ U ∧ u (r, q) ∉ ρ '' U := by
  obtain ⟨U₀, hU₀, hpU₀, hU₀K, hρU₀, hρU₀K, hdisj⟩ :=
    exists_disjoint_involution_neighborhood ρ hρ K hK hKρ hpK (havoid s)
  let O : Set (ℝ × M) := (Ioo 0 1 ×ˢ U₀) ∩ (compactTimeTargetTrace (ρ.comp u))ᶜ
  have hO : IsOpen O := (isOpen_Ioo.prod hU₀).inter
    (isCompact_compactTimeTargetTrace (ρ.comp u)).isClosed.isOpen_compl
  have hpO : ((t : ℝ), u (s, t)) ∈ O := by
    refine ⟨⟨ht, hpU₀⟩, ?_⟩
    rw [mem_compl_iff, mem_compactTimeTargetTrace_iff]
    rintro ⟨r, hr⟩
    exact havoid r hr.symm
  obtain ⟨T, U, hT, hU, htT, hpU, hTU⟩ := isOpen_prod_iff.mp hO _ _ hpO
  have hUU₀ : U ⊆ U₀ := fun x hx ↦ (hTU (show ((t : ℝ), x) ∈ T ×ˢ U from ⟨htT, hx⟩)).1.2
  have hρU : IsOpen (ρ '' U) := by
    rw [hρ.image_eq_preimage_symm]
    exact hU.preimage ρ.continuous
  refine ⟨T, U, hT, hU, htT, hpU, (fun a ha ↦ (hTU (show (a, u (s, t)) ∈ T ×ˢ U from ⟨ha, hpU⟩)).1.1),
    hUU₀.trans hU₀K, hρU, (image_mono hUU₀).trans hρU₀K,
    hdisj.mono hUU₀ (image_mono hUU₀), ?_⟩
  intro q hq r
  have hn : ρ (u (r, q)) ∉ U := by
    intro hu
    exact (hTU (show ((q : ℝ), ρ (u (r, q))) ∈ T ×ˢ U from ⟨hq, hu⟩)).2 ⟨(r, q), rfl⟩
  refine ⟨hn, ?_⟩
  rintro ⟨x, hx, heq⟩
  apply hn
  rw [← heq, hρ x]
  exact hx

end Topology

section Native

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord D L₀ L₁}

/-- Avoiding finite partners and both actual chord endpoints excludes the
entire compactified involution slice of an actual native strip. -/
theorem Strip.no_compact_partner_of_finite_and_ends
    (u : Strip D input output) (ρ : C(M, M)) (s t : ChordInterval)
    (hfinite : ∀ a : ℝ, u.map (s, t) ≠ ρ (u.map (stripParameter a, t)))
    (houtput : u.map (s, t) ≠ ρ (output.val t))
    (hinput : u.map (s, t) ≠ ρ (input.val t)) :
    ∀ r : ChordInterval, u.map (s, t) ≠ ρ (u.map (r, t)) := by
  apply compactSlice_avoided_of_finite_and_ends (ρ.comp u.map) t (u.map (s, t)) hfinite
  · simpa only [ContinuousMap.comp_apply, u.atOutput] using houtput
  · simpa only [ContinuousMap.comp_apply, u.atInput] using hinput

/-- A paired perturbation support window for an actual native strip, including
separation from its two asymptotic chords and the closed prescribed model. -/
theorem Strip.exists_paired_perturbation_window [T2Space M]
    (u : Strip D input output) (ρ : C(M, M)) (hρ : Involutive ρ)
    (K : Set M) (hK : IsClosed K) (hKρ : ∀ x, ρ x ∈ K ↔ x ∈ K)
    (s t : ChordInterval) (ht : (t : ℝ) ∈ Ioo 0 1) (hpK : u.map (s, t) ∉ K)
    (hfinite : ∀ a : ℝ, u.map (s, t) ≠ ρ (u.map (stripParameter a, t)))
    (houtput : u.map (s, t) ≠ ρ (output.val t))
    (hinput : u.map (s, t) ≠ ρ (input.val t)) :
    ∃ T : Set ℝ, ∃ U : Set M,
      IsOpen T ∧ IsOpen U ∧ (t : ℝ) ∈ T ∧ u.map (s, t) ∈ U ∧
      T ⊆ Ioo 0 1 ∧ U ⊆ Kᶜ ∧ IsOpen (ρ '' U) ∧ ρ '' U ⊆ Kᶜ ∧
      Disjoint U (ρ '' U) ∧
      ∀ q : ChordInterval, (q : ℝ) ∈ T → ∀ r : ChordInterval,
        ρ (u.map (r, q)) ∉ U ∧ u.map (r, q) ∉ ρ '' U :=
  exists_paired_compactStrip_window u.map ρ hρ K hK hKρ s t ht hpK
    (u.no_compact_partner_of_finite_and_ends ρ s t hfinite houtput hinput)

end Native

end JainFirst.Floer
