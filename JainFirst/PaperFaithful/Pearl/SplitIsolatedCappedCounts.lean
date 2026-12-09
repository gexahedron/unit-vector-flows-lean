module

public import JainFirst.PaperFaithful.Pearl.SplitIsolatedCappedClasses
import all JainFirst.PaperFaithful.Pearl.SplitIsolatedCappedClasses
import all JainFirst.Floer.SplitProductRigidStrips
import all JainFirst.Floer.SplitProductGenerators
import all JainFirst.Floer.SplitProductCounts

/-! Weighted counts and the tensor formula on actual isolated native self-strips. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

section Single

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) (L : Set M)
  (caps : ∀ g : HamiltonianChord A L L, SelfChordReferenceCap L g.val g.property.1 g.property.2.1)
  {k : Type} [Field k] {χ : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}

/-- The finite weighted count on the isolated points of the native strip quotient. -/
def selfIsolatedStripWeightedCount
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L) (ModuleCat.of ℤ (Additive kˣ)) χ)
    (x y : HamiltonianChord A L L) [Finite (IsolatedStrip x y)] : k :=
  weightedCount (selfIsolatedStripCappedClass A L caps x y) (characterValue β.evaluate.toAddMonoidHom)

end Single

section Split

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB) (P : StripData (formA.prod formB))
  (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
  (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
  (hJ : ∀ (t : ℝ) (p : M × N) (w : TangentSpace (I.prod J) p),
    P.complexStructure.tangentEndomorphism (t, p) w =
      (A.complexStructure.tangentEndomorphism (t, p.1) w.1,
        B.complexStructure.tangentEndomorphism (t, p.2) w.2))
  (L : Set M) (K : Set N)
  (capA : ∀ g : HamiltonianChord A L L, SelfChordReferenceCap L g.val g.property.1 g.property.2.1)
  (capB : ∀ g : HamiltonianChord B K K, SelfChordReferenceCap K g.val g.property.1 g.property.2.1)
  {k : Type} [Field k]
  {χA : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
  {χB : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of N)}
  (βA : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L) (ModuleCat.of ℤ (Additive kˣ)) χA)
  (βB : BackgroundBrane (TopPair.ofSubset (X := TopCat.of N) K) (ModuleCat.of ℤ (Additive kˣ)) χB)

local notation "caps" => splitSelfChordCap A B P hAform hBform hH L K capA capB
local notation "βP" => productBrane (pairFst L K) (pairSnd L K) βA βB
local notation "projClass" => splitSelfStripModuliProjectedClass A B P hAform hBform hH L K capA capB
local notation "pair" => chordPair A B P hAform hBform hH
local notation "cA" => selfIsolatedStripCappedClass A L capA
local notation "cB" => selfIsolatedStripCappedClass B K capB
local notation "wA" => βA.evaluate.toAddMonoidHom
local notation "wB" => βB.evaluate.toAddMonoidHom

/-- The coefficient of a product orbit is the genuine product-brane
evaluation on its full capped class. It factors through the actual projections. -/
theorem splitSelfStripModuli_weight_eq_projected
    {x y : HamiltonianChord P (L ×ˢ K) (L ×ˢ K)} (q : StripModuli x y) :
    characterValue (βP).evaluate.toAddMonoidHom (selfStripModuliCappedClass P (L ×ˢ K) caps q) =
      characterValue (productCharacter (K := kˣ) wA wB) (projClass q) := by
  unfold characterValue
  apply congrArg (fun u : Additive kˣ ↦ (u.toMul : k))
  exact productBrane_evaluate (pairFst L K) (pairSnd L K) βA βB
    (selfStripModuliCappedClass P (L ×ˢ K) caps q)

variable
  (hsa : ∀ a : HamiltonianChord A L L, IsOpen ({chordStationaryStrip A a} : Set (Strip A a a)))
  (hsb : ∀ b : HamiltonianChord B K K, IsOpen ({chordStationaryStrip B b} : Set (Strip B b b)))
  (a a' : HamiltonianChord A L L) (b b' : HamiltonianChord B K K)

local notation "fromPair" => rigidStripFromPair A B P hAform hBform hH hJ hsa hsb a a' b b'
local notation "rigidEquiv" => rigidStripEquiv A B P hAform hBform hH hJ hsa hsb a a' b b'

/-- Actual product-brane coefficients are preserved by insertion of the
stationary factor. The inactive projected class is zero, so its weight is one. -/
theorem splitSelfIsolated_weight_rigidStripFromPair
    (u : RigidPair (fun a a' : HamiltonianChord A L L ↦ IsolatedStrip a a')
      (fun b b' : HamiltonianChord B K K ↦ IsolatedStrip b b') (a,b) (a',b')) :
    characterValue (βP).evaluate.toAddMonoidHom
      (selfIsolatedStripCappedClass P (L ×ˢ K) caps (pair a b) (pair a' b') (fromPair u)) =
      characterValue (productCharacter (K := kˣ) wA wB) (rigidClass cA cB u) := by
  rw [selfIsolatedStripCappedClass, splitSelfStripModuli_weight_eq_projected,
    splitSelfStripModuliProjectedClass_rigidStripFromPair]

variable [∀ x y : HamiltonianChord A L L, Finite (IsolatedStrip x y)]
  [∀ x y : HamiltonianChord B K K, Finite (IsolatedStrip x y)]

/-- The actual isolated product-strip count is the split coefficient.
Its finiteness comes from the geometric isolated-strip equivalence. -/
theorem splitSelfIsolated_weightedCount_eq_coefficient :
    letI : Finite (IsolatedStrip (pair a b) (pair a' b')) := Finite.of_equiv _ (rigidEquiv).symm
    selfIsolatedStripWeightedCount P (L ×ˢ K) caps βP (pair a b) (pair a' b') =
      splitCoefficient (fun x y ↦ selfIsolatedStripWeightedCount A L capA βA x y)
        (fun x y ↦ selfIsolatedStripWeightedCount B K capB βB x y) (a,b) (a',b') := by
  classical
  let e := rigidEquiv
  let : Finite (IsolatedStrip (pair a b) (pair a' b')) := Finite.of_equiv _ e.symm
  let c (q : IsolatedStrip (pair a b) (pair a' b')) := projClass q.val
  let w := characterValue (productCharacter (K := kˣ) wA wB)
  let cP := selfIsolatedStripCappedClass P (L ×ˢ K) caps (pair a b) (pair a' b')
  change weightedCount cP (characterValue (βP).evaluate.toAddMonoidHom) = _
  have hWeights : weightedCount cP (characterValue (βP).evaluate.toAddMonoidHom) = weightedCount c w := by
    unfold weightedCount
    apply Finset.sum_congr rfl
    intro u _
    exact splitSelfStripModuli_weight_eq_projected A B P hAform hBform hH L K capA capB βA βB u.val
  have hClass (u : IsolatedStrip (pair a b) (pair a' b')) : c u = rigidClass cA cB (e u) := by
    have h := splitSelfStripModuliProjectedClass_rigidStripFromPair A B P hAform hBform hH
      hJ L K capA capB hsa hsb a a' b b' (e u)
    change c (e.symm (e u)) = _ at h
    rwa [Equiv.symm_apply_apply] at h
  exact hWeights.trans ((weightedCount_of_equiv c (rigidClass cA cB) e hClass w).trans
    (weightedCount_character cA cB wA wB (a,b) (a',b')))

end Split

end JainFirst.Floer.SplitProduct
