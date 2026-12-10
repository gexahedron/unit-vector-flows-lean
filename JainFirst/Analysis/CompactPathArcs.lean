module

public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Subpath
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Order.Compact

@[expose] public noncomputable section

open Set Function Topology
open scoped unitInterval

namespace JainFirst.Analysis.CompactPathArcs

variable {Y : Type*} [TopologicalSpace Y]

private def ArcJoined (S : Set Y) (a b : Y) : Prop :=
  a = b ∨ ∃ p : Path a b, Injective p ∧ range p ⊆ S

private theorem convexComb_injective {a b : ℝ} {x y : Icc a b} (hxy : x ≠ y) :
    Injective (Icc.convexComb x y) := by
  intro s t hst
  apply Subtype.ext
  have hv := congrArg Subtype.val hst
  simp only [Icc.coe_convexComb] at hv
  have hxy' : (y : ℝ) - (x : ℝ) ≠ 0 := by
    intro hzero
    apply hxy
    exact Subtype.ext (sub_eq_zero.mp hzero).symm
  have hprod : ((s : ℝ) - (t : ℝ)) * ((y : ℝ) - (x : ℝ)) = 0 := by
    nlinarith [hv]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hxy')

private theorem subpath_injective {a b : Y} (p : Path a b) (hp : Injective p)
    {u v : unitInterval} (huv : u ≠ v) : Injective (p.subpath u v) :=
  hp.comp (convexComb_injective huv)

/-- Pasting two injective paths is injective when their only common value is
at the supplied common endpoint. This is a private proof step for one action. -/
private theorem trans_injective {a b c : Y} (p : Path a b) (q : Path b c)
    (hp : Injective p) (hq : Injective q)
    (hinter : ∀ s t : unitInterval, p s = q t → s = 1 ∧ t = 0) :
    Injective (p.trans q) := by
  intro s t hst
  apply Subtype.ext
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [Path.trans_apply, dite_eq_left hs, dite_eq_left ht] at hst
      have hv := congrArg Subtype.val (hp hst)
      nlinarith [hv]
    · simp only [Path.trans_apply, dite_eq_left hs, dite_eq_right ht] at hst
      have hv : 2 * (t : ℝ) - 1 = 0 := congrArg Subtype.val (hinter _ _ hst).2
      exfalso
      apply ht
      nlinarith [hv]
  · by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [Path.trans_apply, dite_eq_right hs, dite_eq_left ht] at hst
      have hv : 2 * (s : ℝ) - 1 = 0 := congrArg Subtype.val (hinter _ _ hst.symm).2
      exfalso
      apply hs
      nlinarith [hv]
    · simp only [Path.trans_apply, dite_eq_right hs, dite_eq_right ht] at hst
      have hv := congrArg Subtype.val (hq hst)
      nlinarith [hv]

private theorem arcJoined_mono {S T : Set Y} (hST : S ⊆ T) {a b : Y}
    (h : ArcJoined S a b) : ArcJoined T a b := by
  rcases h with hab | ⟨p, hp, hpS⟩
  · exact Or.inl hab
  · exact Or.inr ⟨p, hp, hpS.trans hST⟩

private theorem arcJoined_symm {S : Set Y} {a b : Y} (h : ArcJoined S a b) :
    ArcJoined S b a := by
  rcases h with hab | ⟨p, hp, hpS⟩
  · exact Or.inl hab.symm
  · refine Or.inr ⟨p.symm, ?_, ?_⟩
    · exact hp.comp unitInterval.symm_bijective.injective
    · simpa only [Path.symm_range] using hpS

/-- Last-intersection splice, using the original two compact arc images. -/
private theorem arcJoined_trans [T2Space Y] {S : Set Y} {a b c : Y}
    (hab : ArcJoined S a b) (hbc : ArcJoined S b c) : ArcJoined S a c := by
  rcases hab with rfl | ⟨p, hp, hpS⟩
  · exact hbc
  rcases hbc with rfl | ⟨q, hq, hqS⟩
  · exact Or.inr ⟨p, hp, hpS⟩
  by_cases hac : a = c
  · exact Or.inl hac
  let T : Set unitInterval := q ⁻¹' range p
  have hTcompact : IsCompact T :=
    ((isCompact_range p.continuous).isClosed.preimage q.continuous).isCompact
  have hTnonempty : T.Nonempty := by
    refine ⟨0, ?_⟩
    change q 0 ∈ range p
    exact ⟨1, by simp⟩
  obtain ⟨v, hv⟩ := hTcompact.exists_isGreatest hTnonempty
  obtain ⟨u, hu⟩ := hv.1
  -- hu is the original equality p u = q v, with no change of either map.
  by_cases hv1 : v = 1
  · have huc : p u = c := by simpa only [hv1, Path.target] using hu
    have hu0 : u ≠ 0 := by
      intro hu0
      apply hac
      simpa only [hu0, Path.source] using huc
    let r : Path a c := (p.subpath 0 u).cast p.source.symm huc.symm
    refine Or.inr ⟨r, subpath_injective p hp (Ne.symm hu0), ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hpS ⟨Icc.convexComb 0 u s, rfl⟩
  · by_cases hu0 : u = 0
    · have hqva : q v = a := by simpa only [hu0, Path.source] using hu.symm
      let r : Path a c := (q.subpath v 1).cast hqva.symm q.target.symm
      refine Or.inr ⟨r, subpath_injective q hq hv1, ?_⟩
      rintro _ ⟨s, rfl⟩
      exact hqS ⟨Icc.convexComb v 1 s, rfl⟩
    · let A : Path (p 0) (p u) := p.subpath 0 u
      let B : Path (p u) (q 1) := (q.subpath v 1).cast hu rfl
      have hA : Injective A := subpath_injective p hp (Ne.symm hu0)
      have hB : Injective B := subpath_injective q hq hv1
      have hinter : ∀ s t : unitInterval, A s = B t → s = 1 ∧ t = 0 := by
        intro s t hst
        let w : unitInterval := Icc.convexComb v 1 t
        have hwmem : w ∈ T := by
          change q w ∈ range p
          exact ⟨Icc.convexComb 0 u s, hst⟩
        have hwv : w = v :=
          le_antisymm (hv.2 hwmem) (Icc.le_convexComb v.2.2 t)
        have ht0 : t = 0 := convexComb_injective hv1 (by
          simpa only [Icc.convexComb_zero] using hwv)
        have hbval : B t = p u := by rw [ht0]; exact B.source
        have hs1 : s = 1 := hA (hst.trans (hbval.trans A.target.symm))
        exact ⟨hs1, ht0⟩
      let r : Path a c := (A.trans B).cast p.source.symm q.target.symm
      refine Or.inr ⟨r, trans_injective A B hA hB hinter, ?_⟩
      have hAS : range A ⊆ S := by
        rintro _ ⟨s, rfl⟩
        exact hpS ⟨Icc.convexComb 0 u s, rfl⟩
      have hBS : range B ⊆ S := by
        rintro _ ⟨s, rfl⟩
        exact hqS ⟨Icc.convexComb v 1 s, rfl⟩
      change range (A.trans B) ⊆ S
      rw [Path.trans_range]
      exact union_subset hAS hBS

/-- Exact IVT reuse in the real coordinate chart. This lemma alone does not
supply the arbitrary locally-real theorem. -/
private theorem real_segment_range_subset {a b : ℝ} (p : Path a b) :
    range (Path.segment a b) ⊆ range p := by
  rw [Path.range_segment, segment_eq_uIcc]
  exact (isPreconnected_range p.continuous).ordConnected.uIcc_subset
    p.source_mem_range p.target_mem_range

/-- A chart-contained original path has a contained endpoint arc, or equal
endpoints. OpenPartialHomeomorph has the actual open source/target fields. -/
private theorem arcJoined_of_chart {a b : Y} (p : Path a b)
    (e : OpenPartialHomeomorph Y ℝ) (hpSource : range p ⊆ e.source) :
    ArcJoined (range p) a b := by
  by_cases hab : a = b
  · exact Or.inl hab
  have ha : a ∈ e.source := hpSource p.source_mem_range
  have hb : b ∈ e.source := hpSource p.target_mem_range
  let q : Path (e a) (e b) := p.map' (e.continuousOn.mono hpSource)
  let s : Path (e a) (e b) := Path.segment (e a) (e b)
  have hsRange : range s ⊆ range q := real_segment_range_subset q
  have hqTarget : range q ⊆ e.target := by
    rintro _ ⟨t, rfl⟩
    exact e.map_source (hpSource ⟨t, rfl⟩)
  have hsTarget : range s ⊆ e.target := hsRange.trans hqTarget
  have heab : e a ≠ e b := fun heq => hab (e.injOn ha hb heq)
  have hs : Injective s := Path.segment_injective_of_ne heab
  let r : Path a b :=
    (s.map' (e.continuousOn_symm.mono hsTarget)).cast
      (e.left_inv ha).symm (e.left_inv hb).symm
  refine Or.inr ⟨r, ?_, ?_⟩
  · intro u v huv
    apply hs
    exact e.symm.injOn (hsTarget ⟨u, rfl⟩) (hsTarget ⟨v, rfl⟩) huv
  · rintro _ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := hsRange ⟨t, rfl⟩
    change e (p u) = s t at hu
    refine ⟨u, ?_⟩
    change p u = e.symm (s t)
    rw [← hu]
    exact (e.left_inv (hpSource ⟨u, rfl⟩)).symm

/-- Internal bundled-path construction; the public theorem below exposes
all original continuous/injective/endpoint/range conclusions directly. -/
private theorem exists_injective_path_in_range [T2Space Y]
    (hloc : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y ℝ, y ∈ e.source)
    {a b : ℝ} (hab : a < b) (h : Icc a b → Y) (hh : Continuous h)
    (hne : h ⟨a, le_rfl, hab.le⟩ ≠ h ⟨b, hab.le, le_rfl⟩) :
    ∃ α : Path (h ⟨a, le_rfl, hab.le⟩) (h ⟨b, hab.le, le_rfl⟩),
      Injective α ∧ range α ⊆ range h := by
  classical
  choose e he using hloc
  let c : Y → Set (Icc a b) := fun y => h ⁻¹' (e y).source
  have hcOpen : ∀ y, IsOpen (c y) := fun y => (e y).open_source.preimage hh
  have hcCover : univ ⊆ ⋃ y, c y := by
    intro t _
    exact mem_iUnion.2 ⟨h t, he (h t)⟩
  obtain ⟨t, ht0, htMono, ⟨N, hN⟩, htCell⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab.le hcOpen hcCover
  have hStep : ∀ n : ℕ, ArcJoined (range h) (h (t n)) (h (t (n + 1))) := by
    intro n
    obtain ⟨y, hy⟩ := htCell n
    let p : Path (h (t n)) (h (t (n + 1))) := {
      toFun := h ∘ Icc.convexComb (t n) (t (n + 1))
      continuous_toFun := hh.comp (Icc.continuous_convexComb _ _)
      source' := by simp
      target' := by simp }
    have hpSource : range p ⊆ (e y).source := by
      rintro _ ⟨s, rfl⟩
      have htime : Icc.convexComb (t n) (t (n + 1)) s ∈ Icc (t n) (t (n + 1)) :=
        ⟨Icc.le_convexComb (htMono (Nat.le_succ n)) s,
          Icc.convexComb_le (htMono (Nat.le_succ n)) s⟩
      exact hy htime
    have hpRange : range p ⊆ range h := by
      rintro _ ⟨s, rfl⟩
      exact ⟨Icc.convexComb (t n) (t (n + 1)) s, rfl⟩
    exact arcJoined_mono hpRange (arcJoined_of_chart p (e y) hpSource)
  have hReach : ∀ n : ℕ, ArcJoined (range h) (h (t 0)) (h (t n)) := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih => exact arcJoined_trans ih (hStep n)
  have hFirst : t 0 = ⟨a, le_rfl, hab.le⟩ := Subtype.ext ht0
  have hLast : t N = ⟨b, hab.le, le_rfl⟩ := Subtype.ext (hN N le_rfl)
  have hJoin : ArcJoined (range h) (h ⟨a, le_rfl, hab.le⟩) (h ⟨b, hab.le, le_rfl⟩) := by
    simpa only [hFirst, hLast] using hReach N
  rcases hJoin with heq | ⟨α, hα, hαRange⟩
  · exact False.elim (hne heq)
  · exact ⟨α, hα, hαRange⟩

/-- The full arbitrary-path action with all original conclusions explicit.
The same chosen path supplies the continuous function, injectivity, the exact
old endpoint values and containment in the old full image. -/
theorem exists_injective_arc_in_range [T2Space Y]
    (hloc : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y ℝ, y ∈ e.source)
    {a b : ℝ} (hab : a < b) (h : Icc a b → Y) (hh : Continuous h)
    (hne : h ⟨a, le_rfl, hab.le⟩ ≠ h ⟨b, hab.le, le_rfl⟩) :
    ∃ α : Icc (0 : ℝ) 1 → Y,
      Continuous α ∧ Injective α ∧
        α 0 = h ⟨a, le_rfl, hab.le⟩ ∧
        α 1 = h ⟨b, hab.le, le_rfl⟩ ∧ range α ⊆ range h := by
  obtain ⟨p, hp, hpRange⟩ := exists_injective_path_in_range hloc hab h hh hne
  exact ⟨p, p.continuous, hp, p.source, p.target, hpRange⟩

end JainFirst.Analysis.CompactPathArcs
