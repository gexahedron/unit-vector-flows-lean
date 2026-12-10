module

public import JainFirst.Topology.ProperRayLastHits
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.LocallyFinite
public import Mathlib.Topology.Path

/-! Paste the given edge paths on literal closed unit slabs of the new
half-line. The floor choice is used only to define the value; continuity
is proved on the closed cover, including both values at every join. -/

public noncomputable section

open Function Set Topology
open scoped unitInterval

namespace JainFirst.Topology.ProperRay

set_option autoImplicit false

variable {Y : Type*} [TopologicalSpace Y]

@[expose] def rayNat (n : ℕ) : HalfRay :=
  ⟨(n : ℝ), Nat.cast_nonneg n⟩

@[simp] theorem rayNat_val (n : ℕ) : (rayNat n).val = (n : ℝ) := rfl

@[expose] def newSlab (n : ℕ) : Set HalfRay :=
  (Subtype.val : HalfRay → ℝ) ⁻¹' Icc (n : ℝ) ((n : ℝ) + 1)

theorem isClosed_newSlab (n : ℕ) : IsClosed (newSlab n) :=
  isClosed_Icc.preimage continuous_subtype_val

theorem isCompact_newSlab (n : ℕ) : IsCompact (newSlab n) := by
  have hRay : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
  exact hRay.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc

private theorem val_nonneg (r : HalfRay) : 0 ≤ r.val := Set.mem_Ici.mp r.property

theorem mem_newSlab_floor (r : HalfRay) : r ∈ newSlab (Nat.floor r.val) :=
  ⟨Nat.floor_le (val_nonneg r), (Nat.lt_floor_add_one r.val).le⟩

private theorem iUnion_newSlab : (⋃ n : ℕ, newSlab n) = univ :=
  eq_univ_of_forall (fun r ↦ mem_iUnion.mpr ⟨Nat.floor r.val, mem_newSlab_floor r⟩)

private theorem locallyFinite_newSlab : LocallyFinite newSlab := by
  intro r
  let U : Set HalfRay := (Subtype.val : HalfRay → ℝ) ⁻¹' Iio (r.val + 1)
  have hU : U ∈ 𝓝 r :=
    (isOpen_Iio.preimage continuous_subtype_val).mem_nhds (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨N, hN⟩ := exists_nat_gt (r.val + 1)
  refine ⟨U, hU, (Set.finite_Iio N).subset ?_⟩
  intro n hn
  obtain ⟨u, hSlab, hUu⟩ := hn
  have h₁ : (n : ℝ) ≤ u.val := hSlab.1
  have h₂ : u.val < r.val + 1 := hUu
  exact Nat.cast_lt.mp (h₁.trans_lt (h₂.trans hN))

variable {x : ℕ → Y}

@[expose] def pastedRay (A : ∀ n : ℕ, Path (x n) (x (n + 1))) (r : HalfRay) : Y :=
  (A (Nat.floor r.val)).extend (r.val - (Nat.floor r.val : ℝ))

/-- The natural-floor formula agrees with each original arc on the entire
closed slab, also at the right endpoint where floor chooses the next arc. -/
theorem pastedRay_eq_on_newSlab (A : ∀ n : ℕ, Path (x n) (x (n + 1)))
    {n : ℕ} {r : HalfRay} (h : r ∈ newSlab n) :
    pastedRay A r = (A n).extend (r.val - (n : ℝ)) := by
  change (n : ℝ) ≤ r.val ∧ r.val ≤ (n : ℝ) + 1 at h
  rcases lt_or_eq_of_le h.2 with hlt | heq
  · have hfloor := (Nat.floor_eq_iff (val_nonneg r)).mpr ⟨h.1, hlt⟩
    unfold pastedRay
    rw [hfloor]
  · have hval : r.val = ((n + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_succ] using heq
    have hfloor : Nat.floor r.val = n + 1 := by rw [hval, Nat.floor_natCast]
    have hs : r.val - (n : ℝ) = 1 := by linarith
    calc
      pastedRay A r = (A (n + 1)).extend 0 := by
        unfold pastedRay
        rw [hfloor, hval, sub_self]
      _ = (A n).extend 1 := ((A (n + 1)).extend_zero).trans (A n).extend_one.symm
      _ = (A n).extend (r.val - (n : ℝ)) := congrArg (A n).extend hs.symm

@[simp] theorem pastedRay_nat (A : ∀ n : ℕ, Path (x n) (x (n + 1))) (n : ℕ) :
    pastedRay A (rayNat n) = x n := by
  simp only [pastedRay, rayNat_val, Nat.floor_natCast, sub_self, Path.extend_zero]

theorem continuous_pastedRay (A : ∀ n : ℕ, Path (x n) (x (n + 1))) :
    Continuous (pastedRay A) := by
  apply locallyFinite_newSlab.continuous iUnion_newSlab isClosed_newSlab
  intro n
  have hcont : Continuous (fun r : HalfRay ↦ (A n).extend (r.val - (n : ℝ))) :=
    (A n).continuous_extend.comp (continuous_subtype_val.sub continuous_const)
  exact hcont.continuousOn.congr (fun r hr ↦ pastedRay_eq_on_newSlab A hr)

private def floorFraction (r : HalfRay) : unitInterval :=
  ⟨r.val - (Nat.floor r.val : ℝ), ⟨sub_nonneg.mpr (Nat.floor_le (val_nonneg r)),
    (sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using Nat.lt_floor_add_one r.val)).le⟩⟩

private theorem floorFraction_lt_one (r : HalfRay) : (floorFraction r).val < (1 : ℝ) :=
  sub_lt_iff_lt_add.mpr (by simpa only [add_comm] using Nat.lt_floor_add_one r.val)

private theorem pastedRay_floor_apply (A : ∀ n : ℕ, Path (x n) (x (n + 1))) (r : HalfRay) :
    pastedRay A r = A (Nat.floor r.val) (floorFraction r) :=
  (A (Nat.floor r.val)).extend_extends' (floorFraction r)

/-- Adjacent-endpoint-only crossing of the literal compact pieces makes the
pasted map injective. The half-open floor representative never has u=1. -/
theorem injective_pastedRay (A : ∀ n : ℕ, Path (x n) (x (n + 1)))
    (hi : ∀ n, Injective (A n))
    (hcross : ∀ {i j : ℕ}, i < j → ∀ {u v : unitInterval}, A i u = A j v →
      j = i + 1 ∧ u = 1 ∧ v = 0) :
    Injective (pastedRay A) := by
  intro r s h
  rw [pastedRay_floor_apply A r, pastedRay_floor_apply A s] at h
  rcases lt_trichotomy (Nat.floor r.val) (Nat.floor s.val) with hl | he | hg
  · have hu := (hcross hl h).2.1
    exact False.elim ((ne_of_lt (floorFraction_lt_one r)) (congrArg Subtype.val hu))
  · rw [he] at h
    have hv := congrArg Subtype.val (hi _ h)
    change r.val - (Nat.floor r.val : ℝ) = s.val - (Nat.floor s.val : ℝ) at hv
    rw [he] at hv
    apply Subtype.ext
    linarith
  · have hu := (hcross hg h.symm).2.1
    exact False.elim ((ne_of_lt (floorFraction_lt_one s)) (congrArg Subtype.val hu))

/-- On each closed new slab the image is precisely the full corresponding
arc in the original topology. -/
theorem image_newSlab_pastedRay (A : ∀ n : ℕ, Path (x n) (x (n + 1))) (n : ℕ) :
    pastedRay A '' newSlab n = range (A n) := by
  ext y
  constructor
  · rintro ⟨r, hr, rfl⟩
    have hh : (n : ℝ) ≤ r.val ∧ r.val ≤ (n : ℝ) + 1 := hr
    have hu : r.val - (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hh.1, sub_le_iff_le_add.mpr (by simpa only [add_comm] using hh.2)⟩
    exact ⟨⟨_, hu⟩, ((pastedRay_eq_on_newSlab A hr).trans ((A n).extend_apply hu)).symm⟩
  · rintro ⟨u, rfl⟩
    let r : HalfRay := ⟨(n : ℝ) + u.val, add_nonneg (Nat.cast_nonneg n) u.property.1⟩
    have hr : r ∈ newSlab n := by
      change (n : ℝ) ≤ (n : ℝ) + u.val ∧ (n : ℝ) + u.val ≤ (n : ℝ) + 1
      exact ⟨le_add_of_nonneg_right u.property.1, add_le_add_right u.property.2 (n : ℝ)⟩
    have hr' : r.val - (n : ℝ) = u.val := by dsimp [r]; linarith
    exact ⟨r, hr, (pastedRay_eq_on_newSlab A hr).trans
      ((congrArg (A n).extend hr').trans ((A n).extend_extends' u))⟩

end JainFirst.Topology.ProperRay

/-- info: 'JainFirst.Topology.ProperRay.continuous_pastedRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.continuous_pastedRay

/-- info: 'JainFirst.Topology.ProperRay.injective_pastedRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.injective_pastedRay

/-- info: 'JainFirst.Topology.ProperRay.image_newSlab_pastedRay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Topology.ProperRay.image_newSlab_pastedRay
