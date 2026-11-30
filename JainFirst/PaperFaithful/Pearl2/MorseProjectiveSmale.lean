module

public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
public import TauCeti.Geometry.Manifold.Morse.Boundary.Basic
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells
import all JainFirst.Floer.V5.Cards.Morse3Projective
import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Tactic.Abel

/-!
# Morse--Smale transversality of the same constructed RP3 field

The exact flag cells of `rp3SymmetricField` identify its two saddle manifolds
with coordinate hyperplanes in one actual affine chart. Restricting that chart
to both nonzero anchor coordinates retains their open-cell conditions. The
two resulting closed coordinate subspaces span the model space. The pinned
slice-chart tangent-cone theorem then proves actual transversality.
-/

public noncomputable section

open Function Projectivization Set TauCeti
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false

private def saddleChart :
    OpenPartialHomeomorph (ℙ ℝ (Fin 4 → ℝ)) (Fin 3 → ℝ) :=
  (affineOpenPartialHomeomorph (1 : Fin 4)).restr (affineOpen (2 : Fin 4))

private theorem saddleChart_source :
    saddleChart.source = affineOpen (1 : Fin 4) ∩ affineOpen (2 : Fin 4) := by
  simp [saddleChart, (isOpen_affineOpen (2 : Fin 4)).interior_eq]

private theorem saddleChart_apply (x : ℙ ℝ (Fin 4 → ℝ)) :
    saddleChart x = affineChart (1 : Fin 4) x := by
  simp only [saddleChart, OpenPartialHomeomorph.restr_apply, coe_affineOpenPartialHomeomorph]

private theorem saddleChart_mem_maximalAtlas :
    saddleChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin 3 → ℝ) ∞ (ℙ ℝ (Fin 4 → ℝ)) :=
  restr_mem_maximalAtlas _ (affineOpenPartialHomeomorph_mem_maximalAtlas (1 : Fin 4))
    (isOpen_affineOpen (2 : Fin 4))

private def coordinateHyperplane (j : Fin 3) : Submodule ℝ (Fin 3 → ℝ) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).ker

private theorem coordinateHyperplane_closed (j : Fin 3) :
    IsClosed (coordinateHyperplane j : Set (Fin 3 → ℝ)) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).isClosed_ker

private theorem coordinateHyperplanes_sup :
    coordinateHyperplane 2 ⊔ coordinateHyperplane 0 = ⊤ := by
  apply top_unique
  intro v _
  refine Submodule.mem_sup.2 ⟨Pi.single 0 (v 0), ?_, v - Pi.single 0 (v 0), ?_, ?_⟩
  · change (Pi.single 0 (v 0) : Fin 3 → ℝ) 2 = 0
    simp
  · change (v - Pi.single 0 (v 0) : Fin 3 → ℝ) 0 = 0
    simp
  · abel

private theorem saddleChart_unstable :
    IsSliceChart saddleChart (coordinateHyperplane 2 : Set (Fin 3 → ℝ))
      (rp3SymmetricField_adapted.flow.unstableSet (Floer.V5.Morse3.coordinateLine 2)) := by
  apply isSliceChart_iff.2
  intro x hx
  rw [saddleChart_source, mem_inter_iff] at hx
  rw [rp3SymmetricField_mem_unstableSet_iff]
  have hzero := affineChart_zero_iff_not_mem_affineOpen (1 : Fin 4) hx.1 (2 : Fin 3)
  change (x ∈ affineOpen (2 : Fin 4) ∧ ∀ b : Fin 4, 2 < b → x ∉ affineOpen b) ↔
    saddleChart x 2 = 0
  rw [saddleChart_apply]
  have hz : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  rw [hz] at hzero
  convert hzero.symm using 1; norm_num [Fin.forall_fin_succ, hx.2]

private theorem saddleChart_stable :
    IsSliceChart saddleChart (coordinateHyperplane 0 : Set (Fin 3 → ℝ))
      (rp3SymmetricField_adapted.flow.stableSet (Floer.V5.Morse3.coordinateLine 1)) := by
  apply isSliceChart_iff.2
  intro x hx
  rw [saddleChart_source, mem_inter_iff] at hx
  rw [rp3SymmetricField_mem_stableSet_iff]
  have hzero := affineChart_zero_iff_not_mem_affineOpen (1 : Fin 4) hx.1 (0 : Fin 3)
  change (x ∈ affineOpen (1 : Fin 4) ∧ ∀ b : Fin 4, b < 1 → x ∉ affineOpen b) ↔
    saddleChart x 0 = 0
  rw [saddleChart_apply]
  have hz : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide
  rw [hz] at hzero
  convert hzero.symm using 1; norm_num [Fin.forall_fin_succ, hx.1]

/-- CE03/LI02/AD04, adaptation. The unstable index-two manifold and stable
index-one manifold of the same constructed actual field meet transversally.
The two actual anchor coordinates remain nonzero in the common slice chart. -/
theorem rp3SymmetricField_saddles_transverse {y : ℙ ℝ (Fin 4 → ℝ)}
    (hy : y ∈ rp3SymmetricField_adapted.flow.unstableSet (Floer.V5.Morse3.coordinateLine 2) ∩
      rp3SymmetricField_adapted.flow.stableSet (Floer.V5.Morse3.coordinateLine 1)) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 3 → ℝ)
      (rp3SymmetricField_adapted.flow.unstableSet (Floer.V5.Morse3.coordinateLine 2)) y) ⊔
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, Fin 3 → ℝ)
      (rp3SymmetricField_adapted.flow.stableSet (Floer.V5.Morse3.coordinateLine 1)) y) = ⊤ := by
  have hu := (rp3SymmetricField_mem_unstableSet_iff 2 y).1 hy.1
  have hs := (rp3SymmetricField_mem_stableSet_iff 1 y).1 hy.2
  have hyq : y ∈ saddleChart.source := by rw [saddleChart_source]; exact ⟨hs.1, hu.1⟩
  exact IsSliceChart.span_mtangentConeAt_sup_eq_top (by simp) saddleChart_mem_maximalAtlas
    saddleChart_unstable saddleChart_stable (coordinateHyperplane_closed 2)
    (coordinateHyperplane_closed 0) hyq hy.1 hy.2 coordinateHyperplanes_sup

/-- CE03/LI02/AD04, adaptation. The same explicitly constructed symmetric RP3
field is Morse--Smale, using its proved actual projective flag cells. No
transversality, finite-count or perfectness premise is supplied here. -/
theorem rp3SymmetricField_morseSmale : rp3SymmetricField_adapted.IsMorseSmale := by
  apply IsAdaptedPseudoGradient.IsMorseSmale.of_forall_ne_of_manifoldMorseIndex_ne
    Floer.V5.Morse3.rp3_isMorse
  intro a b y ha hb hab ha0 ha3 hb0 hb3 hy
  have hca := mem_criticalPoints_iff_mfderiv_eq_zero.2 ha
  have hcb := mem_criticalPoints_iff_mfderiv_eq_zero.2 hb
  rw [Floer.V5.Morse3.rp3_criticalPoints] at hca hcb
  obtain ⟨a, rfl⟩ := hca
  obtain ⟨b, rfl⟩ := hcb
  simp only [Floer.V5.Morse3.rp3_index, Module.finrank_fin_fun] at ha0 ha3 hb0 hb3
  have ha12 : a = 1 ∨ a = 2 := by
    fin_cases a <;> first | exact (ha0 rfl).elim | exact (ha3 rfl).elim | decide
  have hb12 : b = 1 ∨ b = 2 := by
    fin_cases b <;> first | exact (hb0 rfl).elim | exact (hb3 rfl).elim | decide
  rcases ha12 with rfl | rfl
  · rcases hb12 with rfl | rfl
    · exact (hab rfl).elim
    · have hu := (rp3SymmetricField_mem_unstableSet_iff 1 y).1 hy.1
      have hs := (rp3SymmetricField_mem_stableSet_iff 2 y).1 hy.2
      exact (hs.2 1 (by decide) hu.1).elim
  · rcases hb12 with rfl | rfl
    · exact rp3SymmetricField_saddles_transverse hy
    · exact (hab rfl).elim

/-- CE03/LI02/AD04, adaptation. The named Morse--Smale proof for the same
constructed field, ready for the actual Morse boundary construction. -/
theorem rp3SymmetricField_isMorseSmale : rp3SymmetricField_adapted.IsMorseSmale :=
  rp3SymmetricField_morseSmale

/-- CE03/LI02/AD04, adaptation. Every actual mod-two boundary coefficient of the
same constructed Morse--Smale field vanishes by its exact adjacent count two.
Wrong-degree coefficients vanish by the actual individual Morse indices. -/
@[simp] theorem rp3SymmetricField_morseBoundaryCoeff_zero
    (p q : criticalPoints 𝓘(ℝ, Fin 3 → ℝ) Floer.V5.Morse3.rp3Function) :
    rp3SymmetricField_isMorseSmale.morseBoundaryCoeff Floer.V5.Morse3.rp3_isMorse p q = 0 := by
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  by_cases hind :
      manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) Floer.V5.Morse3.rp3Function p =
        manifoldMorseIndex 𝓘(ℝ, Fin 3 → ℝ) Floer.V5.Morse3.rp3Function q + 1
  · rw [rp3SymmetricField_isMorseSmale.morseBoundaryCoeff_eq_ncard
      Floer.V5.Morse3.rp3_isMorse hind]
    rw [Floer.V5.Morse3.rp3_criticalPoints] at hp hq
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    simp only [Floer.V5.Morse3.rp3_index] at hind
    let k : Fin 3 := ⟨b.val, by omega⟩
    have ha : a = k.succ := Fin.ext (by simpa only [k, Fin.val_succ] using hind)
    have hb : b = k.castSucc := Fin.ext rfl
    change ((rp3SymmetricField_adapted.morseTrajectorySlice
      (Floer.V5.Morse3.coordinateLine a) (Floer.V5.Morse3.coordinateLine b)).ncard :
        ZMod 2) = 0
    rw [ha, hb, ← Nat.card_coe_set_eq]
    exact rp3SymmetricField_adjacentSlice_count_zero k
  · exact rp3SymmetricField_isMorseSmale.morseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one
      Floer.V5.Morse3.rp3_isMorse hind

/-- CE03/LI02/AD04, adaptation. The actual mod-two Morse boundary of the same
constructed Morse--Smale field is zero. The proof checks its actual matrix
coefficients, using the exhaustive two-point trajectory slices. -/
theorem rp3SymmetricField_morseBoundary_zero :
    rp3SymmetricField_isMorseSmale.morseBoundary Floer.V5.Morse3.rp3_isMorse = 0 := by
  ext p q
  simp

end JainFirst.PaperFaithful.Pearl2
