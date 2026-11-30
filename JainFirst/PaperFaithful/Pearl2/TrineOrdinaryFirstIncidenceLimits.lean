module

public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoMarkedLimits
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoTameBounds
public import JainFirst.PaperFaithful.Pearl2.RegMorseIncidenceTransverse
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoVariableCompactness
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence

/-! Ordinary Maslov-two first incidence has one nonconstant disc. Its
ordered marks stay distinct at a varying-structure limit, even when the
minimum and the pulled-back input stable cell move with the Morse datum. -/

public noncomputable section

open Filter Function Metric Projectivization Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped BigOperators LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.Incidence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- In the ordinary positive unary string the actual nonconstant discs
alone contribute their relative classes. Total Maslov two forces one disc,
for every tame trine structure. -/
theorem ordinary_maslovTwo_disc_count {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (hJ : trineProductForm.Tames J) {n : ℕ} (u : Fin n → HolomorphicDisc triangleModel triangle J)
    (hu : ∀ j, (u j).val.Nonconstant)
    (hμ : trineRelativeMaslov (∑ j, (u j).val.relClass) = 2) : n = 1 := by
  have hdisc (j : Fin n) : (2 : ℤ) ≤ trineRelativeMaslov (u j).val.relClass := by
    have h := triangleTame_two_pi_le_disc_area hJ (u j) (hu j)
    rw [triangleDisc_area_maslov, mul_comm 2] at h
    exact_mod_cast (le_of_mul_le_mul_left h Real.pi_pos)
  have hsum : ∑ j, trineRelativeMaslov (u j).val.relClass = (2 : ℤ) := by
    rw [← map_sum, hμ]
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hdisc j)
  rw [hsum] at hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hne : n ≠ 0 := fun h ↦ by subst n; simp at hsum
  omega

/-- Nearby ordinary disc/Morse incidences can only converge to the
actual, distinct antipodal markings of the product-structure incidence.
The moving minimum and the inverse pullback of the stable cell are retained. -/
theorem ordinary_maslovTwo_firstIncidence_limit (i : Fin 3)
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : ∀ n, trineProductForm.Tames (J n)) (hconv : StructuresConverge J triangleProductStructure)
    (u : (n : ℕ) → HolomorphicDisc triangleModel triangle (J n))
    (hu : ∀ n, (u n).val.relClass = trineDiagonalBasis i) (z : ℕ → Fin 2 → discBoundary)
    (hmin : Tendsto (fun n ↦ (u n).val.eval (z n 0)) atTop (𝓝 axialBasePoint))
    (g : ℕ → triangle → triangle) (hg : TendstoUniformlyOn g id atTop univ)
    (hinput : ∀ n, ShearStableOne (projectiveTrineHomeomorph.symm (g n ((u n).val.eval (z n 1))))) :
    ∃ (σ : ℕ → ℕ) (v : MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i))
        (ρ : ℕ → DiscAutomorphism),
      StrictMono σ ∧ v.map.val.eval (v.mark 0) = axialBasePoint ∧
      v.map.val.eval (v.mark 1) = axialBoundary i (-1) ∧
      TendstoUniformlyOn (fun n ↦ (u (σ n)).val ∘ (ρ n).toFun) v.map.val atTop closedDisc ∧
      ∀ j, Tendsto (fun n ↦ (ρ n).invFun (z (σ n) j)) atTop (𝓝 ((v.mark j).val : ℂ)) := by
  have hμ (n : ℕ) : trineRelativeMaslov (u n).val.relClass = 2 := by
    rw [hu n, trineRelativeMaslov_diagonalBasis]
  obtain ⟨σ, v, ρ, w, hσ, -, hmaps, hmarks, heval, hclass⟩ :=
    triangle_maslovTwo_twoMarked_limit J hJ hconv u hμ z
  obtain ⟨n, hn⟩ := hclass.exists
  have hvclass : v.val.relClass = trineDiagonalBasis i := hn.symm.trans (hu (σ n))
  have hEval (j : Fin 2) : Tendsto (fun k ↦ (u (σ k)).val.eval (z (σ k) j)) atTop
      (𝓝 (v.val.eval (w j))) := by
    rw [tendsto_subtype_rng]
    exact heval j
  have h0 : v.val.eval (w 0) = axialBasePoint :=
    tendsto_nhds_unique (hEval 0) (hmin.comp hσ.tendsto_atTop)
  have hg' := hg.seq_tendstoUniformlyOn σ hσ.tendsto_atTop
  have hmoving := hg'.tendsto_comp continuous_id.continuousWithinAt
    (by simpa only [nhdsWithin_univ] using hEval (1 : Fin 2))
  have hclosed : projectiveTrineHomeomorph.symm (v.val.eval (w 1)) ∉ affineOpen (0 : Fin 4) := by
    apply (isOpen_affineOpen (0 : Fin 4)).isClosed_compl.mem_of_tendsto
      (projectiveTrineHomeomorph.symm.continuous.continuousAt.tendsto.comp hmoving)
    filter_upwards with k
    intro hin
    exact ((shearStableOne_iff _).1 (hinput (σ k))).2 ((shear_mem_affineOpen_zero_iff _).2 hin)
  have hd : w 0 ≠ w 1 := by
    intro h
    rw [← h, h0, axialBasePoint_projective] at hclosed
    exact hclosed (by simp [coordinateLine])
  have hInjective : Injective w := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hd hab).elim
    · exact (hd hab.symm).elim
    · rfl
  let v' : MarkedDisc (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i) :=
    ⟨v, hvclass, ⟨w, hInjective⟩⟩
  let p : TriangleTwoMarkedFibre i axialBasePoint := ⟨Quotient.mk _ v', h0⟩
  have he : v.val.eval (w 1) = axialBoundary i (triangleTwoMarkedFibreEquiv i axialBasePoint p).val :=
    triangleTwoMarked_secondEvaluation_eq_axial i p
  have hphase := (axialBoundary_not_mem_affineOpen_zero_iff i
    (triangleTwoMarkedFibreEquiv i axialBasePoint p).val).1 (by simpa only [he] using hclosed)
  exact ⟨σ, v', ρ, hσ, h0, he.trans (congrArg (axialBoundary i) hphase), hmaps, hmarks⟩

end JainFirst.PaperFaithful.Pearl2.Incidence
