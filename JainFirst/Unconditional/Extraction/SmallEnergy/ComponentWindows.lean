module

public import JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.DiscBoundaryExpansionBoundary
import JainFirst.Floer.V4.PolygonCharts.PolygonSideSeparation
import JainFirst.NativeInterface.V2.SingleComponentCompactGeometry

/-!
# Compact source windows on a limiting component

Compact sets on the limiting marked surface eventually lie in the actual moving
surface after rescaling. A compact part of a labelled side lies in one moving
side with the same label, even when the compact set is disconnected.
-/

public noncomputable section

open Filter Set
open scoped Topology

namespace JainFirst.Unconditional.Extraction.SmallEnergy

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem side_subset_surface_inter_boundary {n : ℕ} (d : PolygonDomain n)
    (i : Fin (n + 1)) : d.side i ⊆ d.surface ∩ discBoundary := by
  rw [← DiscBoundaryExpansion.originalSides_partition d]
  exact subset_iUnion (fun j ↦ d.side j) i

/-- Enlarge a compact subset of an open side to a nonempty compact subarc of that side. -/
private theorem exists_compact_preconnected_subarc {n : ℕ} (d : PolygonDomain n)
    (i : Fin (n + 1)) {K : Set ℂ} (hK : IsCompact K) (hKi : K ⊆ d.side i) :
    ∃ C : Set ℂ, IsCompact C ∧ IsPreconnected C ∧ C.Nonempty ∧ K ⊆ C ∧ C ⊆ d.side i := by
  let a := DiscBoundaryExpansion.sideLowerAngle d i
  let b := d.angle i
  let p (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
  have hp : Continuous p := by fun_prop
  have hSide : d.side i = p '' Ioo a b := by rfl
  have hab : a < b := by
    change DiscBoundaryExpansion.sideLowerAngle d i < d.angle i
    unfold DiscBoundaryExpansion.sideLowerAngle
    split_ifs with hi
    · linarith [d.angle_nonneg i, d.angle_lt (Fin.last n)]
    · apply d.ordered
      change i.val - 1 < i.val
      omega
  have ha : p a ∈ range d.puncture := by
    change p (DiscBoundaryExpansion.sideLowerAngle d i) ∈ range d.puncture
    unfold DiscBoundaryExpansion.sideLowerAngle
    split_ifs
    · refine ⟨Fin.last n, ?_⟩
      change p (d.angle (Fin.last n)) = p (d.angle (Fin.last n) - 2 * Real.pi)
      have h := congrArg Subtype.val (Circle.exp_add_two_pi (d.angle (Fin.last n) - 2 * Real.pi))
      rwa [sub_add_cancel] at h
    · exact ⟨_, rfl⟩
  have hb : p b ∈ range d.puncture := ⟨i, rfl⟩
  let mid := (a + b) / 2
  let A := insert mid (Icc a b ∩ p ⁻¹' K)
  have hAcompact : IsCompact A := (isCompact_Icc.inter_right (hK.isClosed.preimage hp)).insert mid
  have hA : A ⊆ Ioo a b := by
    intro t ht
    rcases mem_insert_iff.mp ht with rfl | ht
    · exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
    · have hne := (side_subset_surface_inter_boundary d i (hKi ht.2)).1.2
      exact ⟨lt_of_le_of_ne ht.1.1 (fun h ↦ hne (h ▸ ha)),
        lt_of_le_of_ne ht.1.2 (fun h ↦ hne (h.symm ▸ hb))⟩
  have hAnonempty : A.Nonempty := ⟨mid, mem_insert _ _⟩
  obtain ⟨c, hc⟩ := hAcompact.exists_isLeast hAnonempty
  obtain ⟨e, he⟩ := hAcompact.exists_isGreatest hAnonempty
  refine ⟨p '' Icc c e, isCompact_Icc.image hp, isPreconnected_Icc.image p hp.continuousOn,
    ⟨p c, mem_image_of_mem p ⟨le_rfl, he.2 hc.1⟩⟩, ?_, ?_⟩
  · intro z hz
    have h := hKi hz
    rw [hSide] at h
    obtain ⟨t, ht, rfl⟩ := h
    have htA : t ∈ A := mem_insert_of_mem _ ⟨Ioo_subset_Icc_self ht, hz⟩
    exact mem_image_of_mem p ⟨hc.2 htA, he.2 htA⟩
  · rw [hSide]
    exact image_mono (Icc_subset_Ioo (hA hc.1).1 (hA he.1).2)

variable {O : Type} {n m : ℕ} {X : Fin (n + 2) → O} {Y : Fin (m + 2) → O}
  {ds : ℕ → PolygonDomain (n + 1)} {d : PolygonDomain (m + 1)}
  {φ : ℕ → DiscAutomorphism} {π : Fin (n + 2) → Fin (m + 2)}

/-- Discarding finitely many terms preserves the component limit and its side labels. -/
theorem componentLimit_shift (hLimit : V4.ComponentLimit X Y ds d φ π) (N : ℕ) :
    V4.ComponentLimit X Y (fun k ↦ ds (k + N)) d (fun k ↦ φ (k + N)) π := by
  have hShift := tendsto_add_atTop_nat N
  exact ⟨hLimit.1, hLimit.2.1, fun i ↦ (hLimit.2.2.1 i).comp hShift,
    fun i z hz ↦ hShift.eventually (hLimit.2.2.2 i z hz)⟩

/-- A compact window on the limit avoids all moving punctures after rescaling. -/
theorem componentLimit_eventually_mapsTo_surface (hLimit : V4.ComponentLimit X Y ds d φ π)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ d.surface) :
    ∀ᶠ k in atTop, MapsTo (φ k).toFun K (ds k).surface :=
  NativeInterface.V2.eventually_mapsTo_parentSurface_of_pulledPunctures ds d φ π hLimit.2.2.1 hK hKS

/-- Each compact window in a single limit side maps into one moving side with the same label. -/
theorem componentLimit_eventually_mapsTo_labelledSide (hLimit : V4.ComponentLimit X Y ds d φ π)
    (i : Fin (m + 2)) {K : Set ℂ} (hK : IsCompact K) (hKi : K ⊆ d.side i) :
    ∀ᶠ k in atTop, ∃ j, MapsTo (φ k).toFun K ((ds k).side j) ∧
      FloerGeometry.sideLabels X j = FloerGeometry.sideLabels Y i := by
  obtain ⟨C, hC, hConn, ⟨z₀, hz₀⟩, hKC, hCi⟩ := exists_compact_preconnected_subarc d i hK hKi
  have hSide := hCi.trans (side_subset_surface_inter_boundary d i)
  have hSurface := componentLimit_eventually_mapsTo_surface hLimit hC (hSide.trans inter_subset_left)
  have hLabel := hLimit.2.2.2 i z₀ (hCi hz₀)
  filter_upwards [hSurface, hLabel] with k hk hLabel
  obtain ⟨j, hj, hjLabel⟩ := hLabel
  have hContinuous : ContinuousOn (φ k).toFun C :=
    (φ k).continuous.mono (fun _ hz ↦ (hSide hz).1.1)
  have hTarget : (φ k).toFun '' C ⊆ (ds k).surface ∩ discBoundary := by
    rintro z ⟨w, hw, rfl⟩
    exact ⟨hk hw, (φ k).boundary (hSide hw).2⟩
  have hjSide := DiscBoundaryExpansion.compact_preconnected_subset_originalSide (ds k)
    (hC.image_of_continuousOn hContinuous) (hConn.image _ hContinuous) hTarget
    ⟨(φ k).toFun z₀, mem_image_of_mem _ hz₀, hj⟩
  exact ⟨j, fun z hz ↦ hjSide (mem_image_of_mem _ (hKC hz)), hjLabel⟩

/-- Pointwise readout of the side condition with an eventual bound uniform on the compact window. -/
theorem componentLimit_eventually_labelledSide (hLimit : V4.ComponentLimit X Y ds d φ π)
    (i : Fin (m + 2)) {K : Set ℂ} (hK : IsCompact K) (hKi : K ⊆ d.side i) :
    ∀ᶠ k in atTop, ∀ z ∈ K, ∃ j, (φ k).toFun z ∈ (ds k).side j ∧
      FloerGeometry.sideLabels X j = FloerGeometry.sideLabels Y i := by
  filter_upwards [componentLimit_eventually_mapsTo_labelledSide hLimit i hK hKi] with k hk z hz
  obtain ⟨j, hj, hLabel⟩ := hk
  exact ⟨j, hj hz, hLabel⟩

end JainFirst.Unconditional.Extraction.SmallEnergy
