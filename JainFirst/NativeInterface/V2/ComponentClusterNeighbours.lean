module

public import JainFirst.NativeInterface.V2.ComponentClusterOrder
import all JainFirst.Floer.V4.Coherence

/-! A singleton cluster retains both cyclic neighbours in a stable limit. -/

public section

namespace JainFirst.NativeInterface.V2

open Floer

/-- The first mark encountered after `i` in the cyclic boundary order. -/
def cyclicNext {n : ℕ} (i : Fin (n + 3)) : Fin (n + 3) :=
  if h : i.val + 1 < n + 3 then ⟨i.val + 1, h⟩ else 0

/-- The last mark encountered before `i` in the cyclic boundary order. -/
def cyclicPrev {n : ℕ} (i : Fin (n + 3)) : Fin (n + 3) :=
  if h : 0 < i.val then ⟨i.val - 1, by omega⟩ else Fin.last (n + 2)

/-- The rank of a mark after cutting the cyclic order at `i`. -/
def cyclicRank {n : ℕ} (i j : Fin (n + 3)) : ℕ :=
  if j < i then n + 3 + j.val - i.val else j.val - i.val

theorem cyclicRank_lt {n : ℕ} (i j : Fin (n + 3)) : cyclicRank i j < n + 3 := by
  unfold cyclicRank
  split <;> rename_i h <;> simp only [Fin.lt_def] at h <;> omega

theorem cyclicRank_injective {n : ℕ} (i : Fin (n + 3)) : Function.Injective (cyclicRank i) := by
  intro j k h
  apply Fin.ext
  unfold cyclicRank at h
  split at h <;> rename_i hj <;> split at h <;> rename_i hk <;>
    simp only [Fin.lt_def] at hj hk <;> omega

@[simp] theorem cyclicRank_self {n : ℕ} (i : Fin (n + 3)) : cyclicRank i i = 0 := by
  simp [cyclicRank]

theorem cyclicRank_pos {n : ℕ} {i j : Fin (n + 3)} (h : j ≠ i) : 0 < cyclicRank i j := by
  have hn := (cyclicRank_injective i).ne h
  rw [cyclicRank_self] at hn
  exact Nat.pos_of_ne_zero hn

@[simp] theorem cyclicRank_next {n : ℕ} (i : Fin (n + 3)) : cyclicRank i (cyclicNext i) = 1 := by
  unfold cyclicNext
  split <;> rename_i hi
  · have h : ¬ (⟨i.val + 1, hi⟩ : Fin (n + 3)) < i := by
      simp only [Fin.lt_def]
      omega
    simp only [cyclicRank, ite_eq_right h]
    omega
  · have h : (0 : Fin (n + 3)) < i := by
      simp only [Fin.lt_def, Fin.val_zero]
      omega
    simp only [cyclicRank, ite_eq_left h, Fin.val_zero, add_zero]
    omega

@[simp] theorem cyclicRank_prev {n : ℕ} (i : Fin (n + 3)) : cyclicRank i (cyclicPrev i) = n + 2 := by
  unfold cyclicPrev
  split <;> rename_i hi
  · have h : (⟨i.val - 1, by omega⟩ : Fin (n + 3)) < i := by
      simp only [Fin.lt_def]
      omega
    simp only [cyclicRank, ite_eq_left h]
    omega
  · have h : ¬ Fin.last (n + 2) < i := not_lt_of_ge (Fin.le_last i)
    simp only [cyclicRank, ite_eq_right h, Fin.val_last]
    omega

theorem cyclicNext_ne {n : ℕ} (i : Fin (n + 3)) : cyclicNext i ≠ i := by
  intro h
  have hr := cyclicRank_next i
  rw [h, cyclicRank_self] at hr
  omega

theorem cyclicPrev_ne {n : ℕ} (i : Fin (n + 3)) : cyclicPrev i ≠ i := by
  intro h
  have hr := cyclicRank_prev i
  rw [h, cyclicRank_self] at hr
  omega

theorem cyclicNext_ne_prev {n : ℕ} (i : Fin (n + 3)) : cyclicNext i ≠ cyclicPrev i := by
  intro h
  have hr := cyclicRank_next i
  rw [h, cyclicRank_prev] at hr
  omega

theorem cyclicRank_lt_iff {n : ℕ} {i j l : Fin (n + 3)} (hj : j ≠ i) (hl : l ≠ i) :
    cyclicRank i j < cyclicRank i l ↔
      (i < j ∧ j < l) ∨ (j < l ∧ l < i) ∨ (l < i ∧ i < j) := by
  have hj' : j.val ≠ i.val := fun h ↦ hj (Fin.ext h)
  have hl' : l.val ≠ i.val := fun h ↦ hl (Fin.ext h)
  unfold cyclicRank
  split <;> rename_i h₁ <;> split <;> rename_i h₂ <;>
    simp only [Fin.lt_def] at h₁ h₂ ⊢ <;> omega

private theorem clusterRank_mono {O : Type} {n m : ℕ}
    (X : Fin (n + 3) → O) (Y : Fin (m + 3) → O)
    (ds : ℕ → PolygonDomain (n + 2)) (d : PolygonDomain (m + 2))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 3) → Fin (m + 3))
    (hφ : V4.ComponentLimit X Y ds d φ π) {i : Fin (n + 3)}
    (hSingle : ∀ j, π j = π i → j = i) {j l : Fin (n + 3)}
    (hj : j ≠ i) (hl : l ≠ i) (h : cyclicRank i j ≤ cyclicRank i l) :
    cyclicRank (π i) (π j) ≤ cyclicRank (π i) (π l) := by
  rcases lt_or_eq_of_le h with hlt | heq
  · by_cases hπ : π j = π l
    · rw [hπ]
    · have hj' : π j ≠ π i := fun h ↦ hj (hSingle j h)
      have hl' : π l ≠ π i := fun h ↦ hl (hSingle l h)
      apply le_of_lt
      apply (cyclicRank_lt_iff hj' hl').2
      rcases (cyclicRank_lt_iff hj hl).1 hlt with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact componentLimit_cluster_cyclic X Y ds d φ π hφ h₁ h₂ hj'.symm hπ hl'.symm
      · rcases componentLimit_cluster_cyclic X Y ds d φ π hφ h₁ h₂ hπ hl' hj' with hc | hc | hc
        · exact Or.inr (Or.inl hc)
        · exact Or.inr (Or.inr hc)
        · exact Or.inl hc
      · rcases componentLimit_cluster_cyclic X Y ds d φ π hφ h₁ h₂ hl' hj'.symm (Ne.symm hπ) with hc | hc | hc
        · exact Or.inr (Or.inr hc)
        · exact Or.inl hc
        · exact Or.inr (Or.inl hc)
  · rw [cyclicRank_injective i heq]

/-- Both adjacent source marks map to the corresponding adjacent limit marks. -/
theorem componentLimit_cyclicNeighbours_of_singleton {O : Type} {n m : ℕ}
    (X : Fin (n + 3) → O) (Y : Fin (m + 3) → O)
    (ds : ℕ → PolygonDomain (n + 2)) (d : PolygonDomain (m + 2))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 3) → Fin (m + 3))
    (hφ : V4.ComponentLimit X Y ds d φ π) {i : Fin (n + 3)}
    (hSingle : ∀ j, π j = π i → j = i) :
    π (cyclicNext i) = cyclicNext (π i) ∧ π (cyclicPrev i) = cyclicPrev (π i) := by
  constructor
  · obtain ⟨j, hj⟩ := hφ.1 (cyclicNext (π i))
    have hji : j ≠ i := fun h ↦ cyclicNext_ne (π i) (hj.symm.trans (congrArg π h))
    have hmin : cyclicRank i (cyclicNext i) ≤ cyclicRank i j := by
      rw [cyclicRank_next]
      exact cyclicRank_pos hji
    have hcomp := clusterRank_mono X Y ds d φ π hφ hSingle (cyclicNext_ne i) hji hmin
    rw [hj, cyclicRank_next] at hcomp
    have hpos : 0 < cyclicRank (π i) (π (cyclicNext i)) :=
      cyclicRank_pos fun h ↦ cyclicNext_ne i (hSingle _ h)
    apply cyclicRank_injective (π i)
    rw [cyclicRank_next]
    omega
  · obtain ⟨j, hj⟩ := hφ.1 (cyclicPrev (π i))
    have hji : j ≠ i := fun h ↦ cyclicPrev_ne (π i) (hj.symm.trans (congrArg π h))
    have hmax : cyclicRank i j ≤ cyclicRank i (cyclicPrev i) := by
      rw [cyclicRank_prev]
      have hbound := cyclicRank_lt i j
      omega
    have hcomp := clusterRank_mono X Y ds d φ π hφ hSingle hji (cyclicPrev_ne i) hmax
    rw [hj, cyclicRank_prev] at hcomp
    have hbound := cyclicRank_lt (π i) (π (cyclicPrev i))
    apply cyclicRank_injective (π i)
    rw [cyclicRank_prev]
    omega

end JainFirst.NativeInterface.V2
