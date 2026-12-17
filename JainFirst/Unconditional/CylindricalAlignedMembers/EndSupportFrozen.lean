module

public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas
import all JainFirst.Pairwise.HamiltonianImageStripData
import all JainFirst.Floer.V4.PairExistence.ChordFlowPhysicalFreeRegion

/-!
# Uniform frozen neighborhoods for the actual final-frame end family

The final-frame change of coordinates sends the moving collar to one fixed
spatial collar. Its interior is independent of every end parameter and end
index. Every member is frozen there, and outside the open transverse time
interval, directly from the fields of the supplied `EndFamily`. No chosen
regular member, smaller collar, selected weight or `EndMembers` conclusion
is assumed.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option maxErrors 1
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {E : Type} [Fintype E] [DecidableEq E]

local notation "Full" => (Dart E → UnitSphere)
local notation "Ifull" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

private instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
private instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
private instance : IsManifold Ifull ∞ Full :=
  TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

/-- At an arbitrary transverse time the final-frame endomorphism depends
only on the actual flow and on the original endomorphism at the transported
point. -/
theorem finalFrame_tangentEndomorphism_eq_of_hamiltonian
    {A B : StripData σ} (hH : A.hamiltonian = B.hamiltonian)
    (t : ℝ) (x : Full)
    (hJ : A.complexStructure.tangentEndomorphism (t, chordFlow B 1 t x) =
      B.complexStructure.tangentEndomorphism (t, chordFlow B 1 t x)) :
    (chordFinalFrameData A hσ).complexStructure.tangentEndomorphism (t, x) =
      (chordFinalFrameData B hσ).complexStructure.tangentEndomorphism (t, x) := by
  have hFlow := chordFlow_eq_of_hamiltonian hH
  have he : chordFinalFrameTransport A (hσ).isNondegenerate x t =
      chordFinalFrameTransport B (hσ).isNondegenerate x t := by
    ext v
    calc
      _ = mfderiv Ifull Ifull (chordFlow A 1 t) x v :=
        chordFinalFrameTransport_apply A (hσ).isNondegenerate x t v
      _ = mfderiv Ifull Ifull (chordFlow B 1 t) x v :=
        congrArg (fun f : Full → Full ↦
          (mfderiv Ifull Ifull f x v : Dart E → EuclideanSpace ℝ (Fin 2)))
          (congrFun (congrFun hFlow 1) t)
      _ = _ := (chordFinalFrameTransport_apply B (hσ).isNondegenerate x t v).symm
  ext v
  change (chordFinalFrameFamily A (hσ).isNondegenerate).tangentEndomorphism (t, x) v =
    (chordFinalFrameFamily B (hσ).isNondegenerate).tangentEndomorphism (t, x) v
  rw [chordFinalFrameFamily_apply, chordFinalFrameFamily_apply]
  change (chordFinalFrameTransport A (hσ).isNondegenerate x t).symm
    (A.complexStructure.tangentEndomorphism (t, chordFlow A 1 t x)
      (chordFinalFrameTransport A (hσ).isNondegenerate x t v)) =
    (chordFinalFrameTransport B (hσ).isNondegenerate x t).symm
      (B.complexStructure.tangentEndomorphism (t, chordFlow B 1 t x)
        (chordFinalFrameTransport B (hσ).isNondegenerate x t v))
  rw [he, hFlow, hJ]

variable
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  (Q : EndFamily hRef upper hUpper a U)

local notation "P" => originalHeightData hRef upper hUpper a

/-- The literal final-frame data used by the support construction. -/
def supportFinalData (p : HilbertParameters) (i : Finset E × Bool) : StripData σ :=
  chordFinalFrameData (Q.data p i) hσ

/-- All seed indices have the same full height flow. -/
theorem support_seedFlow_eq (i j : Finset E × Bool) : chordFlow (P i) = chordFlow (P j) := by
  funext r t x
  exact nativeTraceEnds_heightFlow_reference_eq
    (originalReference hRef upper hUpper i) (originalReference hRef upper hUpper j) a r t x

/-- The common open neighborhood of every final-frame chord. Its spatial
definition retains the supplied collar and its actual time-one transport. -/
def endFrozenNeighborhood : Set (ℝ × Full) :=
  {q | chordFlow (P (∅, false)) 1 0 q.2 ∈ interior U}

theorem isOpen_endFrozenNeighborhood :
    IsOpen (endFrozenNeighborhood (hRef := hRef) (upper := upper) (hUpper := hUpper)
      (a := a) (U := U)) := by
  apply isOpen_interior.preimage
  exact (chordFlow_contMDiff (P (∅, false)) (hσ).isNondegenerate).continuous.comp
    ((continuous_const (y := ((1 : ℝ), (0 : ℝ)))).prodMk continuous_snd)

/-- Outside the time interval where perturbations are allowed, every
actual final frame agrees with the retained seed frame. -/
theorem supportFinalData_eq_seed_of_time (p : HilbertParameters) (i : Finset E × Bool)
    {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) (x : Full) :
    (supportFinalData Q p i).complexStructure.tangentEndomorphism (t, x) =
      (originalFinalData hRef upper hUpper a i).complexStructure.tangentEndomorphism (t, x) := by
  apply finalFrame_tangentEndomorphism_eq_of_hamiltonian (Q.sameHamiltonian p i) t x
  apply Q.frozen p i _ (Or.inr ?_)
  intro hf
  change (t ∈ Ioo (0 : ℝ) 1 ∧ chordFlow (P i) 1 t x ∈ (univ : Set Full)) ∧
    chordFlow (P (∅, false)) t 0 (chordFlow (P i) 1 t x) ∉ U at hf
  exact ht hf.1.1

/-- On the supplied moving collar the final-frame members agree with the
seed, uniformly in the parameter and the end index. -/
theorem supportFinalData_eq_seed_of_collar (p : HilbertParameters) (i : Finset E × Bool)
    (t : ℝ) (x : Full) (hx : chordFlow (P (∅, false)) 1 0 x ∈ U) :
    (supportFinalData Q p i).complexStructure.tangentEndomorphism (t, x) =
      (originalFinalData hRef upper hUpper a i).complexStructure.tangentEndomorphism (t, x) := by
  apply finalFrame_tangentEndomorphism_eq_of_hamiltonian (Q.sameHamiltonian p i) t x
  apply Q.frozen p i _ (Or.inr ?_)
  intro hf
  change (t ∈ Ioo (0 : ℝ) 1 ∧ chordFlow (P i) 1 t x ∈ (univ : Set Full)) ∧
    chordFlow (P (∅, false)) t 0 (chordFlow (P i) 1 t x) ∉ U at hf
  have hpoint : chordFlow (P (∅, false)) t 0 (chordFlow (P i) 1 t x) =
      chordFlow (P (∅, false)) 1 0 x := by
    rw [support_seedFlow_eq (hRef := hRef) (upper := upper) (hUpper := hUpper)
      (a := a) i (∅, false)]
    exact chordFlow_trans (P (∅, false)) (hσ).isNondegenerate 1 t 0 x
  exact hf.2 (hpoint.symm ▸ hx)

/-- The comparison is with the same family's zero member, not a freshly
selected reference or an independently chosen collar. -/
theorem supportFinalData_eq_zero_of_frozen (p : HilbertParameters) (i : Finset E × Bool)
    {q : ℝ × Full} (hq : q ∈ endFrozenNeighborhood
      (hRef := hRef) (upper := upper) (hUpper := hUpper) (a := a) (U := U)) :
    (supportFinalData Q p i).complexStructure.tangentEndomorphism q =
      (supportFinalData Q 0 i).complexStructure.tangentEndomorphism q := by
  exact (supportFinalData_eq_seed_of_collar Q p i q.1 q.2 (interior_subset hq)).trans
    (supportFinalData_eq_seed_of_collar Q 0 i q.1 q.2 (interior_subset hq)).symm

end JainFirst.Unconditional.CylindricalAlignedMembers
