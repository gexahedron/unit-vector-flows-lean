module

public import JainFirst.PaperFaithful.Pearl2.HighUnaryTwoDiscCoordinates
import all JainFirst.PaperFaithful.Pearl2.HighUnaryTwoDiscCoordinates
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier
import all JainFirst.PaperFaithful.Pearl2.RoundMinimumMarkedVariation
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence

/-! The literal two-marked disc orbits at the two ends of a high string. -/

public noncomputable section

open Function Projectivization Set TauCeti
open JainFirst.Floer JainFirst.Floer.V5.Morse3
open scoped LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.HighUnary

open FirstUnaryCarrier FirstUnaryMorseBoundary FirstUnaryStrings Incidence MiddleUnary RoundUnary TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

private def phaseMark (r : ℝ) : {w : Circle // w ≠ 1} := secondMark (sourcePhase r) (sourcePhase_ne_one r)

private theorem phase_parameter_recover (r : ℝ) :
    ((sourcePhase r : Circle) : ℂ).im / (1 - ((sourcePhase r : Circle) : ℂ).re) = r := by
  change ((2 * r) / (r ^ 2 + 1)) / (1 - (r ^ 2 - 1) / (r ^ 2 + 1)) = r
  have hd : r ^ 2 + 1 ≠ 0 := (phaseDen_pos r).ne'
  have he : 1 - (r ^ 2 - 1) / (r ^ 2 + 1) = 2 / (r ^ 2 + 1) := by field_simp [hd]; ring
  rw [he]
  field_simp [hd]

private theorem phaseMark_injective : Injective phaseMark := by
  intro r s h
  have hPhase : sourcePhase r = sourcePhase s := congrArg Subtype.val h
  simpa only [phase_parameter_recover] using congrArg (fun w : Circle ↦
    (w : ℂ).im / (1 - (w : ℂ).re)) hPhase

/-- Lower bead with the minimum as its first marked evaluation. -/
def lowerOrbit (i : Fin 3) (r : ℝ) : MarkedOrbit :=
  ⟨⟨trineDiagonalBasis i, (triangleTwoMarkedOrbit i axialBasePoint (phaseMark r)).val⟩, diagonal_ne_zero i⟩

/-- Upper bead with the top as its second marked evaluation. -/
def upperOrbit (j : Fin 3) (s : ℝ) : MarkedOrbit :=
  ⟨⟨trineDiagonalBasis j, swapOrbit (triangleTwoMarkedOrbit j p₃ (phaseMark s)).val⟩, diagonal_ne_zero j⟩

@[simp] theorem lowerOrbit_class (i : Fin 3) (r : ℝ) :
    (lowerOrbit i r).relClass = trineDiagonalBasis i := by simp [lowerOrbit, MarkedOrbit.relClass]

@[simp] theorem upperOrbit_class (j : Fin 3) (s : ℝ) :
    (upperOrbit j s).relClass = trineDiagonalBasis j := by simp [upperOrbit, MarkedOrbit.relClass]

theorem lowerOrbit_exterior (i : Fin 3) (r : ℝ) : (lowerOrbit i r).eval 0 = p₀ :=
  (triangleTwoMarkedOrbit i axialBasePoint (phaseMark r)).property.trans trineShearMorsePoint_zero.symm

theorem upperOrbit_exterior (j : Fin 3) (s : ℝ) : (upperOrbit j s).eval 1 = p₃ := by
  change DiscModuli.eval 1 (swapOrbit (triangleTwoMarkedOrbit j p₃ (phaseMark s)).val) = p₃
  rw [swapOrbit_eval]
  exact (triangleTwoMarkedOrbit j p₃ (phaseMark s)).property

theorem lowerOrbit_interior (i : Fin 3) (r : ℝ) :
    trineShearCoordinates ((lowerOrbit i r).eval 1) = lowerPoint i r := by
  let q := triangleTwoMarkedOrbit i axialBasePoint (phaseMark r)
  have h := triangleTwoMarked_secondEvaluation_eq_axial i q
  rw [triangleTwoMarkedFibreEquiv_orbit] at h
  change DiscModuli.eval 1 q.val = axialBoundary i (sourcePhase r) at h
  change shearDiffeomorph (projectiveTrineHomeomorph.symm (DiscModuli.eval 1 q.val)) = _
  rw [h, axial_sourcePhase_projective]
  simp [shearDiffeomorph, coe_mapDiffeomorph, map_mk, lowerPoint, lowerVector]

theorem upperOrbit_interior (j : Fin 3) (s : ℝ) :
    trineShearCoordinates ((upperOrbit j s).eval 0) = upperPoint j s := by
  let q := triangleTwoMarkedOrbit j p₃ (phaseMark s)
  have h := secondEvaluation_eq_based j p₃ q
  rw [triangleTwoMarkedFibreEquiv_orbit] at h
  change DiscModuli.eval 1 q.val = basedBoundary j p₃ (sourcePhase s) at h
  change shearDiffeomorph (projectiveTrineHomeomorph.symm (DiscModuli.eval 0 (swapOrbit q.val))) = _
  rw [swapOrbit_eval]
  change shearDiffeomorph (projectiveTrineHomeomorph.symm (DiscModuli.eval 1 q.val)) = _
  rw [h, basedTop_projective]
  simp [shearDiffeomorph, coe_mapDiffeomorph, map_mk, upperPoint, upperVector]

theorem lowerOrbit_exhaustive (a : MarkedOrbit) (hμ : trineRelativeMaslov a.relClass = 2)
    (he : a.eval 0 = p₀) : ∃ i r, lowerOrbit i r = a := by
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support a.representative.map
    (a.representative.class_eq.symm ▸ hμ)
  have hB : a.relClass = trineDiagonalBasis i := a.representative.class_eq.symm.trans hi
  obtain ⟨⟨B, q⟩, hne⟩ := a
  change B = trineDiagonalBasis i at hB
  subst B
  let v : TriangleTwoMarkedFibre i axialBasePoint := ⟨q, he.trans trineShearMorsePoint_zero⟩
  let w := triangleTwoMarkedFibreEquiv i axialBasePoint v
  obtain ⟨r, hr⟩ := sourcePhase_exhaustive w.val (RoundUnary.phase_not_one w)
  have hv : triangleTwoMarkedOrbit i axialBasePoint (phaseMark r) = v := by
    apply (triangleTwoMarkedFibreEquiv i axialBasePoint).injective
    rw [triangleTwoMarkedFibreEquiv_orbit]
    exact Subtype.ext hr
  exact ⟨i, r, Subtype.ext (congrArg (Sigma.mk (trineDiagonalBasis i)) (congrArg Subtype.val hv))⟩

theorem upperOrbit_exhaustive (a : MarkedOrbit) (hμ : trineRelativeMaslov a.relClass = 2)
    (he : a.eval 1 = p₃) : ∃ j s, upperOrbit j s = a := by
  obtain ⟨j, hj⟩ := triangle_product_maslovTwo_support a.representative.map
    (a.representative.class_eq.symm ▸ hμ)
  have hB : a.relClass = trineDiagonalBasis j := a.representative.class_eq.symm.trans hj
  obtain ⟨⟨B, q⟩, hne⟩ := a
  change B = trineDiagonalBasis j at hB
  subst B
  let v : TriangleTwoMarkedFibre j p₃ := ⟨swapOrbit q, by rw [swapOrbit_eval]; exact he⟩
  let w := triangleTwoMarkedFibreEquiv j p₃ v
  obtain ⟨s, hs⟩ := sourcePhase_exhaustive w.val (RoundUnary.phase_not_one w)
  have hv : triangleTwoMarkedOrbit j p₃ (phaseMark s) = v := by
    apply (triangleTwoMarkedFibreEquiv j p₃).injective
    rw [triangleTwoMarkedFibreEquiv_orbit]
    exact Subtype.ext hs
  refine ⟨j, s, Subtype.ext ?_⟩
  apply congrArg (Sigma.mk (trineDiagonalBasis j))
  have hh := congrArg (fun v' : TriangleTwoMarkedFibre j p₃ ↦ swapOrbit v'.val) hv
  exact hh.trans (swapOrbit_twice q)

theorem lowerOrbit_injective (i : Fin 3) : Injective (lowerOrbit i) := by
  intro r s he
  have hq := eq_of_heq ((Sigma.ext_iff.mp (congrArg Subtype.val he)).2)
  have hv : triangleTwoMarkedOrbit i axialBasePoint (phaseMark r) =
      triangleTwoMarkedOrbit i axialBasePoint (phaseMark s) := Subtype.ext hq
  apply phaseMark_injective
  have h := congrArg (triangleTwoMarkedFibreEquiv i axialBasePoint) hv
  rwa [triangleTwoMarkedFibreEquiv_orbit, triangleTwoMarkedFibreEquiv_orbit] at h

theorem upperOrbit_injective (j : Fin 3) : Injective (upperOrbit j) := by
  intro r s he
  have hq := eq_of_heq ((Sigma.ext_iff.mp (congrArg Subtype.val he)).2)
  have hv : triangleTwoMarkedOrbit j p₃ (phaseMark r) =
      triangleTwoMarkedOrbit j p₃ (phaseMark s) := by
    apply Subtype.ext
    have h := congrArg swapOrbit hq
    change swapOrbit (swapOrbit (triangleTwoMarkedOrbit j p₃ (phaseMark r)).val) =
      swapOrbit (swapOrbit (triangleTwoMarkedOrbit j p₃ (phaseMark s)).val) at h
    rwa [swapOrbit_twice, swapOrbit_twice] at h
  apply phaseMark_injective
  have h := congrArg (triangleTwoMarkedFibreEquiv j p₃) hv
  rwa [triangleTwoMarkedFibreEquiv_orbit, triangleTwoMarkedFibreEquiv_orbit] at h

end JainFirst.PaperFaithful.Pearl2.HighUnary
