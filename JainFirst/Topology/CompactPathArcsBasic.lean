module

public import Mathlib.Topology.Path
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Choose

/-!
# Joining two arcs without retaining loops

The last intersection of two compact injective paths gives an injective path
between their outer endpoints inside the union of their original images.
Only Hausdorffness is needed. This is the finite concatenation step used to
extract an arc from a path in a space with real local coordinates.
-/

public noncomputable section

open Function Set
open scoped unitInterval

namespace JainFirst.Topology.CompactPathArcs

set_option autoImplicit false

variable {X : Type*} [TopologicalSpace X]

/-- A subpath parametrized affinely, with no stationary interval added. -/
@[expose] def affineSubpath {x y : X} (p : Path x y) (a b : unitInterval) :
    Path (p a) (p b) where
  toFun := p ∘ Icc.convexComb a b
  continuous_toFun := p.continuous.comp (Icc.continuous_convexComb a b)
  source' := by simp
  target' := by simp

@[simp] theorem affineSubpath_apply {x y : X} (p : Path x y)
    (a b t : unitInterval) :
    affineSubpath p a b t = p (Icc.convexComb a b t) := rfl

theorem affineSubpath_range_subset {x y : X} (p : Path x y)
    (a b : unitInterval) : range (affineSubpath p a b) ⊆ range p := by
  rintro z ⟨t, rfl⟩
  exact ⟨Icc.convexComb a b t, rfl⟩

theorem affineSubpath_injective {x y : X} {p : Path x y}
    (hp : Injective p) {a b : unitInterval} (hab : a ≠ b) :
    Injective (affineSubpath p a b) := by
  intro u v huv
  have heq := congrArg Subtype.val (hp huv)
  change (1 - (u : ℝ)) * a + u * b = (1 - (v : ℝ)) * a + v * b at heq
  have hab' : (b : ℝ) - a ≠ 0 := by
    intro h
    apply hab
    exact Subtype.ext (sub_eq_zero.mp h).symm
  have hmul : ((b : ℝ) - a) * ((u : ℝ) - v) = 0 := by nlinarith [heq]
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hab'))

/-- Concatenation is injective when each part is injective and they meet only
at the joining endpoints. -/
theorem trans_injective {x y z : X} {p : Path x y} {q : Path y z}
    (hp : Injective p) (hq : Injective q)
    (hjoint : ∀ u v, p u = q v → u = 1 ∧ v = 0) :
    Injective (p.trans q) := by
  intro u v huv
  simp only [Path.trans_apply] at huv
  split_ifs at huv with hu hv hw
  · have h := congrArg Subtype.val (hp huv)
    apply Subtype.ext
    dsimp at h
    linarith
  · have h := congrArg Subtype.val (hjoint _ _ huv).2
    dsimp at h
    exfalso
    linarith
  · have h := congrArg Subtype.val (hjoint _ _ huv.symm).2
    dsimp at h
    exfalso
    linarith
  · have h := congrArg Subtype.val (hq huv)
    apply Subtype.ext
    dsimp at h
    linarith

/-- Two points are either equal or joined by an injective path inside `s`. -/
@[expose] def ArcJoinedIn (s : Set X) (x y : X) : Prop :=
  x = y ∨ ∃ p : Path x y, Injective p ∧ range p ⊆ s

theorem ArcJoinedIn.refl (s : Set X) (x : X) : ArcJoinedIn s x x :=
  Or.inl rfl

theorem ArcJoinedIn.mono {s t : Set X} {x y : X}
    (h : ArcJoinedIn s x y) (hst : s ⊆ t) : ArcJoinedIn t x y := by
  rcases h with h | ⟨p, hp, hps⟩
  · exact Or.inl h
  · exact Or.inr ⟨p, hp, hps.trans hst⟩

variable [T2Space X]

/-- The last intersection of two compact arcs removes all loops from their
concatenation, without adding points to their images. -/
theorem ArcJoinedIn.trans {s : Set X} {x y z : X}
    (hxy : ArcJoinedIn s x y) (hyz : ArcJoinedIn s y z) :
    ArcJoinedIn s x z := by
  rcases hxy with rfl | ⟨p, hp, hps⟩
  · exact hyz
  rcases hyz with rfl | ⟨q, hq, hqs⟩
  · exact Or.inr ⟨p, hp, hps⟩
  by_cases hxz : x = z
  · exact Or.inl hxz
  let visits : Set unitInterval := q ⁻¹' range p
  have hclosed : IsClosed visits :=
    (isCompact_range p.continuous).isClosed.preimage q.continuous
  have hnonempty : visits.Nonempty := by
    refine ⟨0, ?_⟩
    change q 0 ∈ range p
    exact ⟨1, by simp⟩
  obtain ⟨b, hbmem, hbmax⟩ := hclosed.isCompact.exists_isGreatest hnonempty
  obtain ⟨a, hab⟩ := hbmem
  have hlast (u v : unitInterval) (hv : b ≤ v) (huv : p u = q v) : v = b := by
    exact le_antisymm (hbmax ⟨u, huv⟩) hv
  by_cases ha : a = 0
  · have hb : b ≠ 1 := by
      intro hb
      apply hxz
      simpa [ha, hb] using hab
    let tail : Path x z :=
      (affineSubpath q b 1).cast (by simpa [ha] using hab) (by simp)
    exact Or.inr ⟨tail, affineSubpath_injective hq hb,
      (affineSubpath_range_subset q b 1).trans hqs⟩
  by_cases hb : b = 1
  · let initial : Path x z :=
      (affineSubpath p 0 a).cast (by simp) (by simpa [hb] using hab.symm)
    exact Or.inr ⟨initial, affineSubpath_injective hp (Ne.symm ha),
      (affineSubpath_range_subset p 0 a).trans hps⟩
  let initial : Path x (p a) := (affineSubpath p 0 a).cast (by simp) rfl
  let tail : Path (p a) z := (affineSubpath q b 1).cast hab (by simp)
  have hi : Injective initial := affineSubpath_injective hp (Ne.symm ha)
  have ht : Injective tail := affineSubpath_injective hq hb
  have hjoint : ∀ u v, initial u = tail v → u = 1 ∧ v = 0 := by
    intro u v huv
    have hv : Icc.convexComb b 1 v = b :=
      hlast _ _ (Icc.le_convexComb (by exact le_top) v) huv
    have hu : Icc.convexComb 0 a u = a := by
      apply hp
      change p (Icc.convexComb 0 a u) = q (Icc.convexComb b 1 v) at huv
      rw [hv, ← hab] at huv
      exact huv
    constructor
    · have h := affineSubpath_injective hp (Ne.symm ha)
      apply h
      change p (Icc.convexComb 0 a u) = p (Icc.convexComb 0 a 1)
      rw [hu, Icc.convexComb_one]
    · have h := affineSubpath_injective hq hb
      apply h
      change q (Icc.convexComb b 1 v) = q (Icc.convexComb b 1 0)
      rw [hv, Icc.convexComb_zero]
  refine Or.inr ⟨initial.trans tail, trans_injective hi ht hjoint, ?_⟩
  rw [Path.trans_range]
  exact union_subset
    ((affineSubpath_range_subset p 0 a).trans hps)
    ((affineSubpath_range_subset q b 1).trans hqs)

end JainFirst.Topology.CompactPathArcs
