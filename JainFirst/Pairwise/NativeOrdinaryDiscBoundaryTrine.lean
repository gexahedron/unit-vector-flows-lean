module

public import JainFirst.Pairwise.NativeOrdinaryDiscBoundaryCore
public import JainFirst.Pairwise.TrineHeightCriticalClassConservation
public import JainFirst.Pairwise.NativeHeightTrineBoundaryPotentials

/-!
# The local height disc limit in its original native potential fibre

The local trine datum uses a different native coefficient presentation from
an ordinary graph stage. This attachment retains that presentation, its
original background branes and both physical boundary names. The very disc
in the physical first-bubble witness gives a point of the native marked
evaluation fibre at the proved principal node. The same source coefficient
is the principal coefficient times evaluation on this fibre element.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Complex Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryDiscBoundary

open Floer Floer.V4 StripCompactness TrineAmbient NativeTorusWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {D : StripData trineProductForm}
  {input output : HamiltonianChord D globalTrine globalEquators}
  {u : ℕ → Strip D input output} (C : TrineHeightCriticalBoundaryProfile u)
  {upper : Bool}
  (w : PhysicalFirstBubbleWitness C.shiftedSource trineSpatialInclusion
    upper C.point (2 * Real.pi))
  (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
    (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
  (hd : w.component = Sum.inr d)

/-- The retained local principal node, on its actual physical boundary. -/
def trinePrincipalNode : ↥(if upper then globalEquators else globalTrine) :=
  ⟨C.principalStrip.map (stripParameter C.point.re, chordParameter C.point.im), by
    rw [C.physicalFirstDisc_attachment w d hd]
    exact d.val.boundary (by simp)⟩

@[simp] theorem trinePrincipalNode_val :
    (trinePrincipalNode C w d hd : TrineProduct) =
      C.principalStrip.map (stripParameter C.point.re, chordParameter C.point.im) := rfl

include C w hd in
/-- Critical physical energy gives the native determinant Maslov two
for this same disc, without a supplied index or a substitute component. -/
theorem trineFirstDisc_maslov_two : trineNativeBoundaryMaslov upper d.val.relClass = 2 := by
  obtain ⟨d', hd', _, hArea⟩ := trinePhysicalFirstBubble_critical_disc w
  have hSame : d' = d := Sum.inr.inj (hd'.symm.trans hd)
  subst d'
  exact (trineNativeBoundaryDisc_area_eq_two_pi_iff upper d.val).mp hArea

/-- The original one-marked native fibre element is represented by the
retained physical disc at its original mark `1`. -/
def trineFirstDiscFibre :
    MaslovTwoEvaluationFiber
      (D.complexStructure.freezeSmooth (if upper then 1 else 0))
      (trineNativeBoundaryMaslov upper) (trinePrincipalNode C w d hd) :=
  fibreAtNode (trineNativeBoundaryMaslov upper) d
    (trineFirstDisc_maslov_two C w d hd) (trinePrincipalNode C w d hd)
    (C.physicalFirstDisc_attachment w d hd)

@[simp] theorem trineFirstDiscFibre_class :
    (trineFirstDiscFibre C w d hd).1.val = d.val.relClass := rfl

/-- The complete original local coefficient has the paper's boundary
factorization with the actual potential brane and its same fibre element. -/
theorem trineFirstDisc_source_coefficient
    {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∀ᶠ n in atTop,
      nativeStripWeight lambda (nativeLabelStrip (u (C.subsequence (w.sub n)))) =
        nativeStripWeight lambda (nativeLabelStrip C.principalStrip) *
          Additive.toMul (α := Kˣ)
            ((NativeHeightTrine.boundaryBranes lambda upper).evaluate
              (trineFirstDiscFibre C w d hd).1.val) := by
  have hStationary : SplitProduct.StationaryStrip D (nativeLabelStrip C.principalStrip) :=
    C.principalStrip_stationary
  have hEvaluate :
      Additive.toMul (α := Kˣ)
          ((NativeHeightTrine.boundaryBranes lambda upper).evaluate
            (trineFirstDiscFibre C w d hd).1.val) =
        trineNativeBoundaryWeight lambda upper d.val.relClass :=
    NativeHeightTrine.boundaryBranes_evaluate lambda upper d.val.relClass
  filter_upwards [C.physicalFirstDisc_source_nativeWeight lambda ε hH hε hπ w d hd]
    with n hn
  exact hn.trans
    ((congrArg₂ (fun a b : Kˣ ↦ a * b)
      (nativeStripWeight_stationary lambda _ hStationary) hEvaluate).trans
      (one_mul _)).symm

/-- From the retained critical profile, construct a physical first disc
and its native marked-fibre coefficient identity on the same subsequence. -/
theorem exists_trineFirstDisc_coefficient
    {K : Type} [Field K] (lambda : Fin 3 → Kˣ)
    (ε : ℝ)
    (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ (upper : Bool)
      (w : PhysicalFirstBubbleWitness C.shiftedSource trineSpatialInclusion
        upper C.point (2 * Real.pi))
      (d : HolomorphicDisc triangleModel (if upper then globalEquators else globalTrine)
        (D.complexStructure.freezeSmooth (if upper then 1 else 0)))
      (hd : w.component = Sum.inr d),
      ∀ᶠ n in atTop,
        nativeStripWeight lambda (nativeLabelStrip (u (C.subsequence (w.sub n)))) =
          nativeStripWeight lambda (nativeLabelStrip C.principalStrip) *
            Additive.toMul (α := Kˣ)
              ((NativeHeightTrine.boundaryBranes lambda upper).evaluate
                (trineFirstDiscFibre C w d hd).1.val) := by
  obtain ⟨upper, w, _, d, hd, _, _, _⟩ := C.exists_physicalFirstDisc_maslovTwo
  exact ⟨upper, w, d, hd, trineFirstDisc_source_coefficient C w d hd lambda ε hH hε hπ⟩

end JainFirst.Pairwise.NativeOrdinaryDiscBoundary
