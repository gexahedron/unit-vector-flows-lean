module

public import JainFirst.PaperFaithful.Pearl.SplitIsolatedCappedCounts
public import JainFirst.Floer.SplitProductNondegenerateRigid
import all JainFirst.PaperFaithful.Pearl.SplitIsolatedCappedCounts
import all JainFirst.NativeInterface.V2.Data
import all JainFirst.PaperFaithful.Pearl.SplitIsolatedCappedClasses
import all JainFirst.Floer.SplitProductRigidStrips
import all JainFirst.Floer.SplitProductGenerators
import all JainFirst.Floer.SplitProductCounts

/-! Weighted counts and the tensor formula on actual isolated native self-strips. -/

public noncomputable section

open AlgebraicTopology CategoryTheory Set TauCeti
open JainFirst.NativeInterface.V2 (BraneData NondegeneratePair)
open scoped ContDiff Manifold TensorProduct Topology

namespace JainFirst.Floer.SplitProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option Elab.async false


/-- Reindex a split count differential by an exact product generator equivalence. -/
theorem countDifferential_tensor_reindex
    {G H X k : Type*} [CommRing k] [Fintype G] [Fintype H] [productIndex : Fintype X]
    (e : X ≃ G × H) (a : G → G → k) (b : H → H → k) (c : X → X → k)
    (hc : ∀ x y, c x y = splitCoefficient a b (e x) (e y)) :
    (countDifferential c).comp
        ((finsuppTensorFinsupp' k G H).trans (Finsupp.domLCongr e.symm)).toLinearMap =
      ((finsuppTensorFinsupp' k G H).trans (Finsupp.domLCongr e.symm)).toLinearMap.comp
        (JainFirst.splitDifferential (countDifferential a) (countDifferential b)) := by
  let r : ((G × H) →₀ k) ≃ₗ[k] (X →₀ k) := Finsupp.domLCongr e.symm
  let t := finsuppTensorFinsupp' k G H
  let d := countDifferential (splitCoefficient a b)
  let D := countDifferential c
  let s := JainFirst.splitDifferential (countDifferential a) (countDifferential b)
  have hp : c = fun x y ↦ splitCoefficient a b (e x) (e y) :=
    funext fun x ↦ funext (hc x)
  have hRename : D.comp r.toLinearMap = r.toLinearMap.comp d := by
    unfold D
    rw [hp]
    exact countDifferential_rename e.symm (splitCoefficient a b)
  have hTensor : d.comp t.toLinearMap = t.toLinearMap.comp s := countDifferential_tensor a b
  change D.comp (r.toLinearMap.comp t.toLinearMap) = (r.toLinearMap.comp t.toLinearMap).comp s
  calc
    _ = (D.comp r.toLinearMap).comp t.toLinearMap := rfl
    _ = r.toLinearMap.comp (d.comp t.toLinearMap) :=
      congrArg (fun m ↦ m.comp t.toLinearMap) hRename
    _ = _ := congrArg (fun m ↦ r.toLinearMap.comp m) hTensor


/-- The tensor identity for three finite count tables on a pair of generator sets. -/
@[expose] def SplitCountTensorIdentity {G H k : Type*} [CommRing k] [Fintype G] [Fintype H]
    (a : G → G → k) (b : H → H → k) (c : (G × H) → (G × H) → k) : Prop :=
  (countDifferential c).comp (finsuppTensorFinsupp' k G H).toLinearMap =
    (finsuppTensorFinsupp' k G H).toLinearMap.comp
      (JainFirst.splitDifferential (countDifferential a) (countDifferential b))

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
  {k : Type} [fieldK : Field k]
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

variable
  (hsa : ∀ a : HamiltonianChord A L L, IsOpen ({chordStationaryStrip A a} : Set (Strip A a a)))
  (hsb : ∀ b : HamiltonianChord B K K, IsOpen ({chordStationaryStrip B b} : Set (Strip B b b)))
variable [∀ x y : HamiltonianChord A L L, Finite (IsolatedStrip x y)]
  [∀ x y : HamiltonianChord B K K, Finite (IsolatedStrip x y)]

local notation "CA" => HamiltonianChord A L L
local notation "CB" => HamiltonianChord B K K
local notation "CP" => HamiltonianChord P (Set.prod L K) (Set.prod L K)
local notation "chords" => chordEquiv A B P (L₀ := L) (L₁ := L) (K₀ := K) (K₁ := K) hAform hBform hH
local notation "dA" => (fun x y : CA ↦ selfIsolatedStripWeightedCount A L capA βA x y)
local notation "dB" => (fun x y : CB ↦ selfIsolatedStripWeightedCount B K capB βB x y)

/-- The actual weighted count at the paired product endpoints. -/
def splitIsolatedPairedCount (x y : CA × CB) : k :=
  let e := rigidStripEquiv A B P hAform hBform hH hJ hsa hsb x.1 y.1 x.2 y.2
  letI : Finite (IsolatedStrip (pair x.1 x.2) (pair y.1 y.2)) := Finite.of_equiv _ e.symm
  selfIsolatedStripWeightedCount P (L ×ˢ K) caps βP (pair x.1 x.2) (pair y.1 y.2)

local notation "pairedCount" => splitIsolatedPairedCount A B P hAform hBform hH hJ L K capA capB βA βB hsa hsb
local notation "dP" => (fun x y : CP ↦ pairedCount (chords x) (chords y))

/-- The literal product count, indexed by the product chord bijection,
has the split coefficient table on all native product generators. -/
theorem splitSelfIsolatedCappedCount_eq_coefficient (x y : CP) :
    dP x y = splitCoefficient dA dB (chords x) (chords y) := by
  exact splitSelfIsolated_weightedCount_eq_coefficient A B P hAform hBform
    hH hJ L K capA capB βA βB hsa hsb (chords x).1 (chords y).1 (chords x).2 (chords y).2

/-- The literal finite coefficient tables of the two factors and their paired
product give the tensor differential under the free-module pairing. -/
theorem splitSelfIsolatedCappedDifferential_tensor (fintypeA : Fintype CA) (fintypeB : Fintype CB) :
    @SplitCountTensorIdentity CA CB k (@Field.toCommRing k fieldK) fintypeA fintypeB
      dA dB (fun x y : CA × CB ↦ pairedCount x y) := by
  let : Fintype CA := fintypeA
  let : Fintype CB := fintypeB
  apply differential_tensor_of_coefficients
  rintro ⟨a,b⟩ ⟨a',b'⟩
  exact splitSelfIsolated_weightedCount_eq_coefficient A B P hAform hBform
    hH hJ L K capA capB βA βB hsa hsb a a' b b'

end Split

section Nondegenerate

variable {E H M F G N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [I.Boundaryless] [J.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [BoundarylessManifold J N] [CompactSpace N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  (A : StripData formA) (B : StripData formB)
  (hA : formA.IsSymplectic) (hB : formB.IsSymplectic)
  (LA : BraneData I M) (LB : BraneData J N)
  [LA.model.Boundaryless] [LB.model.Boundaryless]
  [IsManifold LA.model ∞ LA.carrier] [IsManifold LB.model ∞ LB.carrier]
  (hndA : NondegeneratePair (I₀ := LA.model) (I₁ := LA.model)
    A hA.isNondegenerate LA.embedding LA.embedding (V4.chordFlow A 0))
  (hndB : NondegeneratePair (I₀ := LB.model) (I₁ := LB.model)
    B hB.isNondegenerate LB.embedding LB.embedding (V4.chordFlow B 0))

local notation "L" => LA.support
local notation "K" => LB.support
local notation "P" => stripDataProduct A B
local notation "hH" => stripDataProduct_hamiltonian A B
local notation "CA" => HamiltonianChord A L L
local notation "CB" => HamiltonianChord B K K
local notation "CP" => HamiltonianChord P (Set.prod L K) (Set.prod L K)
local notation "chords" => chordEquiv A B P (L₀ := L) (L₁ := L) (K₀ := K) (K₁ := K)
  hA.isNondegenerate hB.isNondegenerate hH
local notation "pair" => chordPair A B P hA.isNondegenerate hB.isNondegenerate hH

include hndA hndB in
/-- The paired native isolated space is finite through the actual nondegenerate split bijection. -/
theorem finite_splitSelfIsolatedPair
    (a a' : CA) (b b' : CB) [Finite (IsolatedStrip a a')] [Finite (IsolatedStrip b b')] :
    Finite (IsolatedStrip (pair a b) (pair a' b')) :=
  Finite.of_equiv _ (splitSelfRigidEquiv A B hA hB LA LB hndA hndB a a' b b').symm


end Nondegenerate

end JainFirst.Floer.SplitProduct
