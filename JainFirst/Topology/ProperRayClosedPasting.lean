module

public import JainFirst.Topology.ProperRayArcBarrier
public import JainFirst.Topology.ProperRayFinitePrefixes
public import JainFirst.Topology.ProperRaySlabs
public import Mathlib.Topology.Maps.Proper.Basic

/-! The actual original-topology closed-map/proper-map argument. Compact
escape is used to get local finiteness of the images of the pasted slabs. -/

public noncomputable section

open Function Set Topology

namespace JainFirst.Topology.ProperRay

set_option autoImplicit false

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An open real chart gives an actual compact neighbourhood in the target;
no global locally-compact instance or ambient compactification is needed. -/
theorem exists_compact_mem_nhds_of_locallyReal (hloc : LocallyReal Y) (y : Y) :
    ∃ K : Set Y, IsCompact K ∧ K ∈ 𝓝 y := by
  obtain ⟨e, he⟩ := exists_realChart hloc y
  obtain ⟨a, b, _, hIcc, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds
    (e.open_target.mem_nhds (e.map_source he))
  refine ⟨e.symm '' Icc a b, isCompact_Icc.image_of_continuousOn
    (e.symm.continuousOn.mono hsub), ?_⟩
  have hN := e.symm.image_mem_nhds (e.map_source he) hIcc
  simpa only [e.left_inv he] using hN

/-- Closed-map assembly from compact pieces whose images are locally finite.
The decomposition preserves each actual closed subset of the source. -/
theorem isClosedMap_of_locallyFinite_compact_images [T2Space Y]
    {f : X → Y} (hf : Continuous f) (L : ℕ → Set X)
    (hcov : ∀ x : X, ∃ n : ℕ, x ∈ L n)
    (hK : ∀ n, IsCompact (L n))
    (hLF : LocallyFinite (fun n ↦ f '' L n)) :
    IsClosedMap f := by
  intro D hD
  have hEq : f '' D = ⋃ n : ℕ, f '' (D ∩ L n) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨n, hn⟩ := hcov x
      exact mem_iUnion.mpr ⟨n, x, ⟨hx, hn⟩, rfl⟩
    · intro h
      obtain ⟨n, x, hx, rfl⟩ := mem_iUnion.mp h
      exact ⟨x, hx.1, rfl⟩
  rw [hEq]
  have hLF' : LocallyFinite (fun n ↦ f '' (D ∩ L n)) :=
    hLF.subset (fun _ ↦ image_mono inter_subset_right)
  exact hLF'.isClosed_iUnion (fun n ↦ (((hK n).inter_left hD).image hf).isClosed)

variable [T2Space Y]

omit [T2Space Y] in
/-- Physical compact escape and the growing actual old times make the
individual new closed-slab images locally finite in the original target. -/
theorem locallyFinite_newSlab_images_of_escape (hloc : LocallyReal Y)
    {c γ : HalfRay → Y} (he : EscapesCompacts c) (t : ℕ → HalfRay)
    (ht : ∀ n : ℕ, (n : ℝ) ≤ (t n).val)
    (hs : ∀ n, γ '' newSlab n ⊆ c '' oldWindow (t n)) :
    LocallyFinite (fun n ↦ γ '' newSlab n) := by
  intro y
  obtain ⟨K, hK, hyK⟩ := exists_compact_mem_nhds_of_locallyReal hloc y
  obtain ⟨T, hT⟩ := he K hK
  obtain ⟨N, hN⟩ := exists_nat_gt T
  refine ⟨K, hyK, (Set.finite_Iio N).subset ?_⟩
  intro n hn
  obtain ⟨z, hzSlab, hzK⟩ := hn
  obtain ⟨old, hold, rfl⟩ := hs n hzSlab
  change n < N
  by_contra! hNn
  have hc₁ : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
  have hc₂ : (t n).val ≤ old.val := hold.1
  exact hT old (hN.le.trans (hc₁.trans ((ht n).trans hc₂))) hzK

theorem isClosedMap_pastedRay_of_escape (hloc : LocallyReal Y)
    {c γ : HalfRay → Y} (he : EscapesCompacts c) (hγ : Continuous γ) (t : ℕ → HalfRay)
    (ht : ∀ n : ℕ, (n : ℝ) ≤ (t n).val)
    (hs : ∀ n, γ '' newSlab n ⊆ c '' oldWindow (t n)) :
    IsClosedMap γ :=
  isClosedMap_of_locallyFinite_compact_images hγ newSlab
    (fun r ↦ ⟨Nat.floor r.val, mem_newSlab_floor r⟩) isCompact_newSlab
    (locallyFinite_newSlab_images_of_escape hloc he t ht hs)

end JainFirst.Topology.ProperRay

/-- info: 'JainFirst.Topology.ProperRay.exists_compact_mem_nhds_of_locallyReal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.exists_compact_mem_nhds_of_locallyReal

/-- info: 'JainFirst.Topology.ProperRay.isClosedMap_pastedRay_of_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.isClosedMap_pastedRay_of_escape
