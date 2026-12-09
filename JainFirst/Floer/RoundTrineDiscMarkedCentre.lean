module

public import JainFirst.Floer.RoundTrineDiscSmoothGraph
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoBoundaryReadout
import all JainFirst.DiscSobolevTriangleChart
import all JainFirst.Floer.RoundTrineDiscFiniteTube
import all JainFirst.DiscSobolev

/-!
# The actual marked centre condition is exactly linear in the round graph

The physical inverse flattening is the identity on the fibre over the
source centre. Hence the two linear slice equations of the native
linearization are also the exact nonlinear marked gauge, on the whole
completed map chart and not just infinitesimally.
-/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ENNReal NNReal

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 1900000

local notation "V" => TrineComplexCoordinates

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

/-- The cyclic moment right-inverse family has zero extension at the axial
centre, so the finite flattening fixes the entire central fibre. -/
theorem roundTrineDiscFlattening_centre (i : Fin 3) (v : V) :
    roundTrineDiscFlattening i (0, v) = v := by
  have hz (y : ℂ × ℝ) : rotatedMomentRightInverse i 0 y = 0 := by
    simp [rotatedMomentRightInverse, momentRightInverse, discRotation, Prod.map]
  simp [roundTrineDiscFlattening, hz]

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The exact bounded central slice in the weak model, with the same two
readout components as the paired trine Fredholm inverse. -/
def roundTrineDiscMarkedSlice (hq : 2 < q) (i : Fin 3) :
    RoundTrineDiscWeakGraph hq i →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.snd ℝ TrineSplitPlane (ℝ × ℝ)).comp
    (trineMarkedReadout hq (triangleFactorRotation i))

/-- The smooth Sobolev inverse of the moment flattening does not move the
continuous representative at the source centre. -/
theorem representativeL_roundTrineDiscGraph_centre (hq : 2 < q) (i : Fin 3)
    {x : DiscW1p V q} {ξ : RoundTrineDiscWeakGraph hq i}
    (h : roundTrineDiscFlattenedGraph hq i x = ξ.val) :
    representativeL hq x ⟨0, by simp⟩ = representativeL hq ξ.val ⟨0, by simp⟩ := by
  have hD : triangleDiscCoordinates i 0 = 0 := by simp [triangleDiscCoordinates]
  have hV := representativeL_roundTrineDiscFlattenedGraph hq i x ⟨0, by simp⟩
  rw [h] at hV
  change representativeL hq ξ.val ⟨0, by simp⟩ =
    roundTrineDiscFlattening i (0, representativeL hq x ⟨0, by simp⟩ - triangleDiscCoordinates i 0) at hV
  rw [hD, sub_zero, roundTrineDiscFlattening_centre] at hV
  exact hV.symm

/-- The actual closed-source centre condition is precisely membership in the
bounded linear marked source slice, also after the nonlinear boundary chart. -/
theorem roundTrineDiscMarkedSlice_mem_ker_iff_actualContact (hq : 2 < q) (i : Fin 3)
    {x : DiscW1p V q} {ξ : RoundTrineDiscWeakGraph hq i}
    (h : roundTrineDiscFlattenedGraph hq i x = ξ.val) :
    ξ ∈ (roundTrineDiscMarkedSlice hq i).ker ↔
      markedCentreContact i (representativeL hq x ⟨0, by simp⟩) = 0 := by
  rw [representativeL_roundTrineDiscGraph_centre hq i h]
  let d := markedCentreContact i (representativeL hq ξ.val ⟨0, by simp⟩)
  change (trineMarkedReadout hq (triangleFactorRotation i) ξ).2 = 0 ↔ d = 0
  rw [trineMarkedReadout_contact]
  have he : -Complex.I *
    (((triangleFactorRotation i).symm (representativeL hq ξ.val ⟨0, by simp⟩)).2.1 -
      ((triangleFactorRotation i).symm (representativeL hq ξ.val ⟨0, by simp⟩)).2.2) = d := by
    unfold d markedCentreContact
    rw [triangleShear_apply]
    rfl
  change (-(-Complex.I *
    (((triangleFactorRotation i).symm (representativeL hq ξ.val ⟨0, by simp⟩)).2.1 -
      ((triangleFactorRotation i).symm (representativeL hq ξ.val ⟨0, by simp⟩)).2.2)).im,
      (-Complex.I *
    (((triangleFactorRotation i).symm (representativeL hq ξ.val ⟨0, by simp⟩)).2.1 -
      ((triangleFactorRotation i).symm (representativeL hq ξ.val ⟨0, by simp⟩)).2.2)).re) = 0 ↔ _
  rw [he]
  constructor
  · intro h
    exact Complex.ext (congrArg Prod.snd h) (neg_eq_zero.1 (congrArg Prod.fst h))
  · intro hz
    rw [hz]
    simp

end JainFirst.PaperFaithful.Pearl2
