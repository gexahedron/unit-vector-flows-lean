module

public import JainFirst.PaperFaithful.Pearl.SplitSelfStripCappedClasses
public import JainFirst.Floer.SplitProductWeights
import all JainFirst.Floer.SplitProductWeights

/-! Evaluate the actual product brane on the actual capped product
strip. The projections retain the full integral relative classes; no
decomposition of relative homology or choice of an open-end gauge is used. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB) (P : StripData (formA.prod formB))
  (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
  (hH : ∀ t p, P.hamiltonian (t, p) = A.hamiltonian (t, p.1) + B.hamiltonian (t, p.2))
  (hJ : ∀ (t : ℝ) (p : M × N) (w : TangentSpace (I.prod J) p),
    P.complexStructure.tangentEndomorphism (t, p) w =
      (A.complexStructure.tangentEndomorphism (t, p.1) w.1,
        B.complexStructure.tangentEndomorphism (t, p.2) w.2))
  (L : Set M) (K : Set N)
  (capA : ∀ g : HamiltonianChord A L L,
    SelfChordReferenceCap L g.val g.property.1 g.property.2.1)
  (capB : ∀ g : HamiltonianChord B K K,
    SelfChordReferenceCap K g.val g.property.1 g.property.2.1)
  {k : Type} [Field k]
  {χA : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of M)}
  {χB : CohomologyTwo (ModuleCat.of ℤ (Additive kˣ)) (TopCat.of N)}
  (βA : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L)
    (ModuleCat.of ℤ (Additive kˣ)) χA)
  (βB : BackgroundBrane (TopPair.ofSubset (X := TopCat.of N) K)
    (ModuleCat.of ℤ (Additive kˣ)) χB)
  {input output : HamiltonianChord P (L ×ˢ K) (L ×ˢ K)}

/-- Evaluation on the physical product strip is the sum of the
evaluations on its two actual projected capped strips. -/
theorem selfStripCappedClass_product_evaluate (u : Strip P input output) :
    (productBrane (pairFst L K) (pairSnd L K) βA βB).evaluate
        (selfStripCappedClass P (L ×ˢ K)
          (splitSelfChordCap A B P hAform hBform hH L K capA capB) u) =
      βA.evaluate (selfStripCappedClass A L capA
          (stripFst A B P hAform hBform hH hJ u)) +
        βB.evaluate (selfStripCappedClass B K capB
          (stripSnd A B P hAform hBform hH hJ u)) := by
  rw [productBrane_evaluate]
  have hf := selfStripCappedClass_fst A B P hAform hBform hH hJ L K capA capB u
  have hg := selfStripCappedClass_snd A B P hAform hBform hH hJ L K capA capB u
  have hpf : pairFst L K =
      TopPair.ofSubsetMap (X := TopCat.of (M × N)) (Y := TopCat.of M) (B := L ×ˢ K) (B' := L)
        (TopCat.ofHom ContinuousMap.fst) (fun _ h ↦ h.1) :=
    TopPair.hom_ext_of_fst _ (by rw [TopPair.ofSubsetMap_fst]; rfl)
  have hpg : pairSnd L K =
      TopPair.ofSubsetMap (X := TopCat.of (M × N)) (Y := TopCat.of N) (B := L ×ˢ K) (B' := K)
        (TopCat.ofHom ContinuousMap.snd) (fun _ h ↦ h.2) :=
    TopPair.hom_ext_of_fst _ (by rw [TopPair.ofSubsetMap_fst]; rfl)
  rw [hpf, hpg, hf, hg]

/-- The unit weight is the product of the two actual factor weights. -/
theorem selfStripCappedWeight_product (u : Strip P input output) :
    Additive.toMul (show Additive kˣ from (productBrane (pairFst L K) (pairSnd L K) βA βB).evaluate
        (selfStripCappedClass P (L ×ˢ K)
          (splitSelfChordCap A B P hAform hBform hH L K capA capB) u)) =
      Additive.toMul (show Additive kˣ from βA.evaluate (selfStripCappedClass A L capA
          (stripFst A B P hAform hBform hH hJ u))) *
        Additive.toMul (show Additive kˣ from βB.evaluate (selfStripCappedClass B K capB
          (stripSnd A B P hAform hBform hH hJ u))) := by
  rw [selfStripCappedClass_product_evaluate A B P hAform hBform hH hJ L K capA capB]
  rfl

/-- A stationary second factor contributes the unit, leaving exactly
the first factor's actual capped weight. -/
theorem selfStripCappedWeight_stationary_snd (u : Strip P input output)
    (hu : StationaryStrip B (stripSnd A B P hAform hBform hH hJ u)) :
    Additive.toMul (show Additive kˣ from (productBrane (pairFst L K) (pairSnd L K) βA βB).evaluate
        (selfStripCappedClass P (L ×ˢ K)
          (splitSelfChordCap A B P hAform hBform hH L K capA capB) u)) =
      Additive.toMul (show Additive kˣ from βA.evaluate (selfStripCappedClass A L capA
          (stripFst A B P hAform hBform hH hJ u))) := by
  rw [selfStripCappedWeight_product A B P hAform hBform hH hJ L K capA capB,
    selfStripCappedClass_eq_zero_of_stationary B K capB _ hu, map_zero]
  simp

/-- The same conclusion when the first factor is stationary. -/
theorem selfStripCappedWeight_stationary_fst (u : Strip P input output)
    (hu : StationaryStrip A (stripFst A B P hAform hBform hH hJ u)) :
    Additive.toMul (show Additive kˣ from (productBrane (pairFst L K) (pairSnd L K) βA βB).evaluate
        (selfStripCappedClass P (L ×ˢ K)
          (splitSelfChordCap A B P hAform hBform hH L K capA capB) u)) =
      Additive.toMul (show Additive kˣ from βB.evaluate (selfStripCappedClass B K capB
          (stripSnd A B P hAform hBform hH hJ u))) := by
  rw [selfStripCappedWeight_product A B P hAform hBform hH hJ L K capA capB,
    selfStripCappedClass_eq_zero_of_stationary A L capA _ hu, map_zero]
  simp

end JainFirst.Floer.SplitProduct
