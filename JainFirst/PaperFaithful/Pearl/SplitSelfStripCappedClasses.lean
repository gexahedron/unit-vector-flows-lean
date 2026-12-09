module

public import JainFirst.Floer.SplitProductProjection
public import JainFirst.PaperFaithful.Pearl.ProductSelfChordCaps
public import JainFirst.PaperFaithful.Pearl.SelfChordCappedClassNaturality
public import JainFirst.PaperFaithful.Pearl.StationarySelfChordCappedClass
import all JainFirst.Floer.SplitProductProjection
import all JainFirst.Floer.SplitProductGenerators
import all JainFirst.Floer.SplitProductStrips
import all JainFirst.PaperFaithful.Pearl.ProductSelfChordCaps
import all JainFirst.PaperFaithful.Pearl.SelfChordReferenceCaps

/-! Cap actual split strips with the factor choices. The ordinary
integral classes project to the actual factor solutions. -/

public noncomputable section

open CategoryTheory Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

section Single
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) (L : Set M)
  (caps : ∀ g : HamiltonianChord A L L,
    SelfChordReferenceCap L g.val g.property.1 g.property.2.1)
  {input output : HamiltonianChord A L L}

/-- The ordinary relative class on the physical self pair, with the
negative end cap added and the positive end cap subtracted. -/
def selfStripCappedClass (u : Strip A input output) :
    ↥((TopPair.ofSubset (X := TopCat.of M) L).singularHomology Zₘ 2) :=
  selfBraneSquareCappedRelativeClass (fun _ : Unit ↦ L) () u.map u.atLower u.atUpper
    (caps output) (caps input) u.atOutput u.atInput

/-- An inactive actual factor contributes zero before applying its weight. -/
theorem selfStripCappedClass_eq_zero_of_stationary (u : Strip A input output)
    (hu : StationaryStrip A u) :
    selfStripCappedClass A L caps u = 0 := by
  have hend := stationaryStrip_endpoints A u hu
  subst output
  exact selfBraneSquareCappedRelativeClass_stationary input.val (fun _ : Unit ↦ L) ()
    (caps input) u.map u.atLower u.atUpper u.atOutput u.atInput hu

end Single

section Product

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
  {input output : HamiltonianChord P (L ×ˢ K) (L ×ˢ K)}

/-- Reference caps on the actual split pair project to the chosen caps
of its actual Hamiltonian factor chords. -/
def splitSelfChordCap (g : HamiltonianChord P (L ×ˢ K) (L ×ˢ K)) :
    SelfChordReferenceCap (L ×ˢ K) g.val g.property.1 g.property.2.1 :=
  SelfChordReferenceCap.prod L K g.val g.property.1 g.property.2.1
    (capA (chordFst A B P hAform hBform hH g))
    (capB (chordSnd A B P hAform hBform hH g))

/-- The class of the actual first factor is the first pair projection of
the product's own ordinary integral capped class. -/
theorem selfStripCappedClass_fst (u : Strip P input output) :
    TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (X := TopCat.of (M × N)) (Y := TopCat.of M) (B := L ×ˢ K) (B' := L)
        (TopCat.ofHom ContinuousMap.fst) (fun _ h ↦ h.1)) Zₘ 2
      (selfStripCappedClass P (L ×ˢ K) (splitSelfChordCap A B P hAform hBform hH L K capA capB) u) =
      selfStripCappedClass A L capA (stripFst A B P hAform hBform hH hJ u) := by
  let v := stripFst A B P hAform hBform hH hJ u
  exact selfBraneSquareCappedRelativeClass_naturality
    (fun _ : Unit ↦ L ×ˢ K) (fun _ : Unit ↦ L) () ()
    ContinuousMap.fst (fun _ h ↦ h.1) u.map v.map
    u.atLower u.atUpper v.atLower v.atUpper
    (splitSelfChordCap A B P hAform hBform hH L K capA capB output)
    (splitSelfChordCap A B P hAform hBform hH L K capA capB input)
    (capA _) (capA _) u.atOutput u.atInput v.atOutput v.atInput rfl rfl rfl

/-- The second pair projection gives the exact ordinary class of the
other actual factor solution. -/
theorem selfStripCappedClass_snd (u : Strip P input output) :
    TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (X := TopCat.of (M × N)) (Y := TopCat.of N) (B := L ×ˢ K) (B' := K)
        (TopCat.ofHom ContinuousMap.snd) (fun _ h ↦ h.2)) Zₘ 2
      (selfStripCappedClass P (L ×ˢ K) (splitSelfChordCap A B P hAform hBform hH L K capA capB) u) =
      selfStripCappedClass B K capB (stripSnd A B P hAform hBform hH hJ u) := by
  let v := stripSnd A B P hAform hBform hH hJ u
  exact selfBraneSquareCappedRelativeClass_naturality
    (fun _ : Unit ↦ L ×ˢ K) (fun _ : Unit ↦ K) () ()
    ContinuousMap.snd (fun _ h ↦ h.2) u.map v.map
    u.atLower u.atUpper v.atLower v.atUpper
    (splitSelfChordCap A B P hAform hBform hH L K capA capB output)
    (splitSelfChordCap A B P hAform hBform hH L K capA capB input)
    (capB _) (capB _) u.atOutput u.atInput v.atOutput v.atInput rfl rfl rfl

/-- A stationary first projection has zero actual projected capped class. -/
theorem selfStripCappedClass_fst_eq_zero_of_stationary (u : Strip P input output)
    (hu : StationaryStrip A (stripFst A B P hAform hBform hH hJ u)) :
    TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (X := TopCat.of (M × N)) (Y := TopCat.of M) (B := L ×ˢ K) (B' := L)
        (TopCat.ofHom ContinuousMap.fst) (fun _ h ↦ h.1)) Zₘ 2
      (selfStripCappedClass P (L ×ˢ K) (splitSelfChordCap A B P hAform hBform hH L K capA capB) u) = 0 := by
  rw [selfStripCappedClass_fst A B P hAform hBform hH hJ L K capA capB]
  exact selfStripCappedClass_eq_zero_of_stationary A L capA _ hu

/-- A stationary second projection has zero actual projected capped class. -/
theorem selfStripCappedClass_snd_eq_zero_of_stationary (u : Strip P input output)
    (hu : StationaryStrip B (stripSnd A B P hAform hBform hH hJ u)) :
    TopPair.singularHomologyMap
      (TopPair.ofSubsetMap (X := TopCat.of (M × N)) (Y := TopCat.of N) (B := L ×ˢ K) (B' := K)
        (TopCat.ofHom ContinuousMap.snd) (fun _ h ↦ h.2)) Zₘ 2
      (selfStripCappedClass P (L ×ˢ K) (splitSelfChordCap A B P hAform hBform hH L K capA capB) u) = 0 := by
  rw [selfStripCappedClass_snd A B P hAform hBform hH hJ L K capA capB]
  exact selfStripCappedClass_eq_zero_of_stationary B K capB _ hu

end Product
end JainFirst.Floer.SplitProduct
