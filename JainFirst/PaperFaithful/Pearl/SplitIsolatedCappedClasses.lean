module

public import JainFirst.Floer.SplitProductRigidStrips
public import JainFirst.PaperFaithful.Pearl.CappedStripTranslation
public import JainFirst.PaperFaithful.Pearl.SplitSelfStripWeights
import all JainFirst.Floer.SplitProductWeights
import all JainFirst.Floer.SplitProductRigidStrips
import all JainFirst.Floer.SplitProductStationaryInsertion
import all JainFirst.Floer.SplitProductProjection
import all JainFirst.Floer.SplitProductGenerators
import all JainFirst.Floer.SplitProductStrips
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips

/-! Ordinary capped classes on the actual isolated split strip orbits. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

section Single

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) (L : Set M)
  (caps : ∀ g : HamiltonianChord A L L,
    SelfChordReferenceCap L g.val g.property.1 g.property.2.1)

/-- The ordinary integral relative class of an isolated native quotient point. -/
def selfIsolatedStripCappedClass (x y : HamiltonianChord A L L) (q : IsolatedStrip x y) :
    ↥((TopPair.ofSubset (X := TopCat.of M) L).singularHomology Zₘ 2) :=
  selfStripModuliCappedClass A L caps q.val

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
  (capA : ∀ g : HamiltonianChord A L L,
    SelfChordReferenceCap L g.val g.property.1 g.property.2.1)
  (capB : ∀ g : HamiltonianChord B K K,
    SelfChordReferenceCap K g.val g.property.1 g.property.2.1)

local notation "caps" => splitSelfChordCap A B P hAform hBform hH L K capA capB
local notation "pair" => chordPair A B P hAform hBform hH

/-- Apply the actual two maps of pairs to the capped class of a product orbit. -/
def splitSelfStripModuliProjectedClass {x y : HamiltonianChord P (L ×ˢ K) (L ×ˢ K)}
    (q : StripModuli x y) :
    ↥((TopPair.ofSubset (X := TopCat.of M) L).singularHomology Zₘ 2) ×
      ↥((TopPair.ofSubset (X := TopCat.of N) K).singularHomology Zₘ 2) :=
  let c := selfStripModuliCappedClass P (L ×ˢ K) caps q
  (TopPair.singularHomologyMap (pairFst L K) Zₘ 2 c,
    TopPair.singularHomologyMap (pairSnd L K) Zₘ 2 c)

private theorem pairFst_eq_ofSubsetMap :
    pairFst L K =
      TopPair.ofSubsetMap (X := TopCat.of (M × N)) (Y := TopCat.of M) (B := L ×ˢ K) (B' := L)
        (TopCat.ofHom ContinuousMap.fst) (fun _ h ↦ h.1) :=
  TopPair.hom_ext_of_fst _ (by rw [TopPair.ofSubsetMap_fst]; rfl)

private theorem pairSnd_eq_ofSubsetMap :
    pairSnd L K =
      TopPair.ofSubsetMap (X := TopCat.of (M × N)) (Y := TopCat.of N) (B := L ×ˢ K) (B' := K)
        (TopCat.ofHom ContinuousMap.snd) (fun _ h ↦ h.2) :=
  TopPair.hom_ext_of_fst _ (by rw [TopPair.ofSubsetMap_fst]; rfl)

include hJ in
theorem splitSelfStripModuliProjectedClass_stationaryRight
    (a a' : HamiltonianChord A L L) (b : HamiltonianChord B K K) (q : StripModuli a a') :
    splitSelfStripModuliProjectedClass A B P hAform hBform hH L K capA capB
      (stationaryRightModuliMap A B P hAform hBform hH hJ a a' b q) =
        (selfStripModuliCappedClass A L capA q, 0) := by
  induction q using Quotient.inductionOn with
  | h u =>
    let v := stationaryRightRepresentative A B P hAform hBform hH hJ a a' b u
    change splitSelfStripModuliProjectedClass A B P hAform hBform hH L K capA capB
      (NativeInterface.V2.stripPoint P (pair a b) (pair a' b) v) =
        (selfStripModuliCappedClass A L capA (NativeInterface.V2.stripPoint A a a' u), 0)
    unfold splitSelfStripModuliProjectedClass
    simp only [selfStripModuliCappedClass_stripPoint, Prod.mk.injEq]
    rw [pairFst_eq_ofSubsetMap, pairSnd_eq_ofSubsetMap,
      selfStripCappedClass_fst A B P hAform hBform hH hJ L K capA capB]
    have hFirst : stripFst A B P hAform hBform hH hJ v.val = u.val := by
      rcases u with ⟨u, _⟩
      cases u
      rfl
    have hSecond : StationaryStrip B (stripSnd A B P hAform hBform hH hJ v.val) := fun _ ↦ rfl
    exact ⟨congrArg (selfStripCappedClass A L capA) hFirst,
      selfStripCappedClass_snd_eq_zero_of_stationary A B P hAform hBform hH hJ L K capA capB
        v.val hSecond⟩

include hJ in
theorem splitSelfStripModuliProjectedClass_stationaryLeft
    (b b' : HamiltonianChord B K K) (a : HamiltonianChord A L L) (q : StripModuli b b') :
    splitSelfStripModuliProjectedClass A B P hAform hBform hH L K capA capB
      (stationaryLeftModuliMap A B P hAform hBform hH hJ b b' a q) =
        (0, selfStripModuliCappedClass B K capB q) := by
  induction q using Quotient.inductionOn with
  | h u =>
    let v := stationaryLeftRepresentative A B P hAform hBform hH hJ b b' a u
    change splitSelfStripModuliProjectedClass A B P hAform hBform hH L K capA capB
      (NativeInterface.V2.stripPoint P (pair a b) (pair a b') v) =
        (0, selfStripModuliCappedClass B K capB (NativeInterface.V2.stripPoint B b b' u))
    unfold splitSelfStripModuliProjectedClass
    simp only [selfStripModuliCappedClass_stripPoint, Prod.mk.injEq]
    rw [pairFst_eq_ofSubsetMap, pairSnd_eq_ofSubsetMap,
      selfStripCappedClass_snd A B P hAform hBform hH hJ L K capA capB]
    have hFirst : StationaryStrip A (stripFst A B P hAform hBform hH hJ v.val) := fun _ ↦ rfl
    have hSecond : stripSnd A B P hAform hBform hH hJ v.val = u.val := by
      rcases u with ⟨u, _⟩
      cases u
      rfl
    exact ⟨selfStripCappedClass_fst_eq_zero_of_stationary A B P hAform hBform hH hJ L K capA capB
      v.val hFirst, congrArg (selfStripCappedClass B K capB) hSecond⟩

/-- The actual isolated-orbit construction has the moving factor's full
capped class and zero in the stationary factor. -/
theorem splitSelfStripModuliProjectedClass_rigidStripFromPair
    (hsa : ∀ a : HamiltonianChord A L L,
      IsOpen ({chordStationaryStrip A a} : Set (Strip A a a)))
    (hsb : ∀ b : HamiltonianChord B K K,
      IsOpen ({chordStationaryStrip B b} : Set (Strip B b b)))
    (a a' : HamiltonianChord A L L) (b b' : HamiltonianChord B K K)
    (u : RigidPair (fun a a' : HamiltonianChord A L L ↦ IsolatedStrip a a')
      (fun b b' : HamiltonianChord B K K ↦ IsolatedStrip b b') (a,b) (a',b')) :
    splitSelfStripModuliProjectedClass A B P hAform hBform hH L K capA capB
      (rigidStripFromPair A B P hAform hBform hH hJ hsa hsb a a' b b' u).val =
      rigidClass (selfIsolatedStripCappedClass A L capA) (selfIsolatedStripCappedClass B K capB) u := by
  rcases u with ⟨u, ⟨hu⟩⟩ | ⟨⟨hu⟩, u⟩
  · change b = b' at hu
    subst b'
    exact splitSelfStripModuliProjectedClass_stationaryRight A B P hAform hBform hH hJ L K capA capB
      a a' b u.val
  · change a = a' at hu
    subst a'
    exact splitSelfStripModuliProjectedClass_stationaryLeft A B P hAform hBform hH hJ L K capA capB
      b b' a u.val

end Split

end JainFirst.Floer.SplitProduct
