module

public import JainFirst.Floer.NativeStripBoundaryScaleRectangularSeam

/-!
# Fill the complementary compact strip across its exact collapsed seam

For the transported original map with its three nonphysical rectangular
edges collapsed to the genuine node, replacing the enclosed patch by the
node gives an actual continuous complementary strip square. Its full
exterior paths and the opposite label are unchanged. This construction
supplies the complement itself, not just a label for its class.
-/

public noncomputable section

open Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

/-- The three closed exterior regions of a lower boundary patch, including
the entire matching seam. -/
@[expose] def lowerRectangleExterior (a b m : CI) : Set Square :=
  (Iic a ×ˢ univ) ∪ (Ici b ×ˢ univ) ∪ (univ ×ˢ Ici m)

/-- The actual complementary square obtained by filling the discarded lower
rectangle. Exact original values are retained on the entire exterior,
including the seam itself, and the original lower/upper labels remain. -/
theorem exists_lowerRectangle_complement {M : Type} [TopologicalSpace M] {L₀ L₁ : Set M}
    (f : C(Square, M)) (hf₀ : ∀ z, f (z,0) ∈ L₀) (hf₁ : ∀ z, f (z,1) ∈ L₁)
    {q : M} (hq : q ∈ L₀) (a b m : CI)
    (hLeft : ∀ t ≤ m, f (a,t) = q) (hRight : ∀ t ≤ m, f (b,t) = q)
    (hTop : ∀ s ∈ Icc a b, f (s,m) = q) :
    ∃ (g : C(Square,M)),
      (∀ z ∈ Icc a b ×ˢ Iic m, g z = q) ∧
      (∀ z ∈ lowerRectangleExterior a b m, g z = f z) ∧
      (∀ s, g (s,0) ∈ L₀) ∧ (∀ s, g (s,1) ∈ L₁) ∧
      ∀ t, g (0,t) = f (0,t) ∧ g (1,t) = f (1,t) := by
  classical
  let K := Icc a b ×ˢ Iic m
  let V := lowerRectangleExterior a b m
  have hK : IsClosed K := isClosed_Icc.prod isClosed_Iic
  have hV : IsClosed V := ((isClosed_Iic.prod isClosed_univ).union
    (isClosed_Ici.prod isClosed_univ)).union (isClosed_univ.prod isClosed_Ici)
  have hCover : K ∪ V = univ := by
    ext z
    simp only [K, V, lowerRectangleExterior, mem_union, mem_univ, mem_prod, mem_Icc, mem_Iic, mem_Ici,
      and_true, true_and, iff_true]
    by_cases hA : z.1 ≤ a
    · exact Or.inr (Or.inl (Or.inl hA))
    by_cases hB : b ≤ z.1
    · exact Or.inr (Or.inl (Or.inr hB))
    by_cases hM : m ≤ z.2
    · exact Or.inr (Or.inr hM)
    exact Or.inl ⟨⟨le_of_not_ge hA, le_of_not_ge hB⟩, le_of_not_ge hM⟩
  have hSeam (z : Square) (hz : z ∈ K) (hv : z ∈ V) : f z = q := by
    rcases hv with (hv | hv) | hv
    · have h : z.1 = a := le_antisymm hv.1 hz.1.1
      obtain ⟨s,t⟩ := z
      change s = a at h
      subst s
      exact hLeft t hz.2
    · have h : z.1 = b := le_antisymm hz.1.2 hv.1
      obtain ⟨s,t⟩ := z
      change s = b at h
      subst s
      exact hRight t hz.2
    · have h : z.2 = m := le_antisymm hz.2 hv.2
      obtain ⟨s,t⟩ := z
      change t = m at h
      subst t
      exact hTop s hz.1
  let G (z : Square) : M := if z ∈ K then q else f z
  have hInside (z : Square) (hz : z ∈ K) : G z = q := by simp only [G, ite_eq_left hz]
  have hOutside (z : Square) (hv : z ∈ V) : G z = f z := by
    by_cases hk : z ∈ K
    · exact (hInside z hk).trans (hSeam z hk hv).symm
    · simp only [G, ite_eq_right hk]
  have hGK : ContinuousOn G K := continuousOn_const.congr hInside
  have hGV : ContinuousOn G V := f.continuous.continuousOn.congr hOutside
  let g : C(Square,M) := ⟨G, continuousOn_univ.1 (hCover ▸ hGK.union_of_isClosed hGV hK hV)⟩
  refine ⟨g, hInside, hOutside, ?_, ?_, ?_⟩
  · intro s
    change G (s,0) ∈ L₀
    by_cases hz : (s,0) ∈ K
    · rw [hInside (s,0) hz]
      exact hq
    · have hV' : (s,0) ∈ V := by
        have H : (s,0) ∈ K ∪ V := by rw [hCover]; exact mem_univ _
        exact H.resolve_left hz
      rw [hOutside (s,0) hV']
      exact hf₀ s
  · intro s
    change G (s,1) ∈ L₁
    rw [hOutside (s,1) (Or.inr ⟨mem_univ _, m.property.2⟩)]
    exact hf₁ s
  · intro t
    exact ⟨hOutside (0,t) (Or.inl (Or.inl ⟨a.property.1, mem_univ _⟩)),
      hOutside (1,t) (Or.inl (Or.inr ⟨b.property.2, mem_univ _⟩))⟩

end JainFirst.Floer
