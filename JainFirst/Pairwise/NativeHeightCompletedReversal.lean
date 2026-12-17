module

public import JainFirst.Pairwise.NativeVertexAntipodalCharacter
public import JainFirst.Pairwise.NativeHeightCompletedSwap
public import JainFirst.Pairwise.NativeVertexLaurentCount
public import JainFirst.Native.StripReversalFixedEnds
import all JainFirst.Pairwise.NativeHeightCompletedSwap
import all JainFirst.Native.StripReversalClass
import all JainFirst.Floer.StripClassCore

/-!
# Complete cancellation on the actual antipodally paired height fibre

The physical antipodal reversal acts freely on every isolated native strip
orbit with paired full chord ends. Its signed class action preserves the two
actual closed boundary characters. Specializing the common integer evaluation
in the Laurent field therefore gives one endpoint unit on the entire carrier.
Characteristic two cancels its full summable count. No finite type of all
strips, index filter, regularity hypothesis, or separate degree transformation
is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer Floer.SplitProduct TrineAmbient NativeTrineWeights DiscreteLaurentCounts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "P" => PolygonClass (TopCat.of TrineProduct) nativeLabels
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

variable {K : Type} [Field K]

/-- The common integer specialization preserves the actual closed character
under target antipode and source reversal. -/
theorem nativeDegreeWeight_antipode_closed (lambda : Fin 3 → Kˣ) (a : P)
    (ha : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a = 0) :
    nativeDegreeWeight lambda (-nativeAntipodalLabelledClassMap a) =
      nativeDegreeWeight lambda a :=
  congrArg Additive.toMul (nativeEvaluation_antipode_closed lambda
    (nativeDegreeEvaluation lambda) (nativeDegreeEvaluation_disc lambda) a ha)

/-- One complete end chain determines the reversal ratio of the canonical
coefficient, over any given field. -/
theorem nativeDegreeWeight_antipode_ratio (lambda : Fin 3 → Kˣ) (a b : P)
    (hab : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b) :
    nativeDegreeWeight lambda (-nativeAntipodalLabelledClassMap a) /
        nativeDegreeWeight lambda a =
      nativeDegreeWeight lambda (-nativeAntipodalLabelledClassMap b) /
        nativeDegreeWeight lambda b :=
  congrArg Additive.toMul (nativeEvaluation_antipode_same_boundary lambda
    (nativeDegreeEvaluation lambda) (nativeDegreeEvaluation_disc lambda) a b hab)

/-- The same ratio controls the whole Laurent monomial at once. -/
theorem nativeCompletedWeight_antipode_ratio (lambda : Fin 3 → Kˣ) (a b : P)
    (hab : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels a =
      PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels b) :
    nativeCompletedWeight lambda (-nativeAntipodalLabelledClassMap a) /
        nativeCompletedWeight lambda a =
      nativeCompletedWeight lambda (-nativeAntipodalLabelledClassMap b) /
        nativeCompletedWeight lambda b :=
  nativeDegreeWeight_antipode_ratio (fun i ↦ nativeCompletedUnit (lambda i)) a b hab

variable (ε : ℝ) (D : StripData trineProductForm)
  (hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
  (hρ : ∀ (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p
          (D.complexStructure.tangentEndomorphism (t, p) v))

/-- The strip symmetry has exactly the native antipodal labelled action. -/
theorem nativeHeightReversal_labelledClassMap :
    (nativeHeightReversal ε D hH hρ).labelledClassMap = nativeAntipodalLabelledClassMap := by
  rfl

variable (x : HamiltonianChord D (nativeLabels false) (nativeLabels true))

/-- Actual reversal on the full isolated carrier with antipodally paired ends. -/
def nativeHeightReversalIsolated :
    IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x) ≃ₜ
      IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x) :=
  (nativeHeightReversal ε D hH hρ).fixedEndIsolatedHomeomorph x

/-- The physical self-map is involutive on the original isolated quotient. -/
theorem nativeHeightReversalIsolated_involutive :
    Involutive (nativeHeightReversalIsolated ε D hH hρ x) :=
  (nativeHeightReversal ε D hH hρ).fixedEndIsolatedHomeomorph_involutive x

/-- No orbit in this complete carrier is fixed by reversal. -/
theorem nativeHeightReversalIsolated_ne_self
    (q : IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x)) :
    nativeHeightReversalIsolated ε D hH hρ x q ≠ q :=
  (nativeHeightReversal ε D hH hρ).fixedEndIsolatedHomeomorph_ne_self x
    ambientAntipode_ne_self q

/-- The class of every isolated orbit transforms by the actual signed antipode. -/
theorem nativeHeightReversalIsolated_polygonClass
    (q : IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x)) :
    (nativeHeightReversalIsolated ε D hH hρ x q).val.polygonClass =
      -nativeAntipodalLabelledClassMap q.val.polygonClass := by
  exact ((nativeHeightReversal ε D hH hρ).fixedEndIsolatedHomeomorph_polygonClass x q).trans
    (congrArg (fun f ↦ -f q.val.polygonClass)
      (nativeHeightReversal_labelledClassMap ε D hH hρ))

/-- One actual endpoint unit transports every completed term on the full
isolated paired-end carrier, including the empty-carrier case. -/
theorem exists_nativeHeightCompletedReversal_scalar (lambda : Fin 3 → Kˣ) :
    ∃ c : (LaurentSeries K)ˣ,
      ∀ q : IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x),
        nativeCompletedWeight lambda
            (nativeHeightReversalIsolated ε D hH hρ x q).val.polygonClass =
          c * nativeCompletedWeight lambda q.val.polygonClass := by
  classical
  cases isEmpty_or_nonempty
      (IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x)) with
  | inl he =>
    let := he
    exact ⟨1, fun q ↦ isEmptyElim q⟩
  | inr hn =>
    let q₀ : IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x) := Classical.choice hn
    refine ⟨nativeCompletedWeight lambda (-nativeAntipodalLabelledClassMap q₀.val.polygonClass) /
      nativeCompletedWeight lambda q₀.val.polygonClass, ?_⟩
    intro q
    rw [nativeHeightReversalIsolated_polygonClass]
    exact div_eq_iff_eq_mul.mp (nativeCompletedWeight_antipode_ratio lambda
      q.val.polygonClass q₀.val.polygonClass (nativeModuli_boundary_eq q.val q₀.val))

/-- In characteristic two the complete native count between antipodally paired
full chords vanishes. The carrier may be infinite; only Laurent summability
is required. -/
theorem nativeHeightCompletedReversal_count_eq_zero [CharP K 2] (lambda : Fin 3 → Kˣ)
    (hbelow : BddBelow (range (nativeIsolatedDegree (input := x)
      (output := (nativeHeightReversal ε D hH hρ).chord x))))
    (hfinite : ∀ n : ℤ,
      {q : IsolatedStrip x ((nativeHeightReversal ε D hH hρ).chord x) |
        nativeIsolatedDegree q = n}.Finite) :
    nativeLaurentCount lambda hbelow hfinite = 0 := by
  obtain ⟨c, hc⟩ := exists_nativeHeightCompletedReversal_scalar ε D hH hρ x lambda
  refine hsum_eq_zero_of_scalar_involution (nativeLaurentFamily lambda hbelow hfinite)
    (nativeHeightReversalIsolated ε D hH hρ x)
    (nativeHeightReversalIsolated_involutive ε D hH hρ x)
    (nativeHeightReversalIsolated_ne_self ε D hH hρ x) ?_ (c : LaurentSeries K) ?_
  · intro q
    rw [nativeLaurentFamily_apply]
    exact (nativeCompletedWeight lambda q.val.polygonClass).ne_zero
  · intro q
    rw [nativeLaurentFamily_apply, nativeLaurentFamily_apply]
    exact congrArg (fun u : (LaurentSeries K)ˣ ↦ (u : LaurentSeries K)) (hc q)

end JainFirst.Pairwise.NativeTorusWeights
