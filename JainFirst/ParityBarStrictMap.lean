module

public import JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.ParityCohomologicalUnitTransport
import all JainFirst.BarCohomologyRealization
import all JainFirst.ParityTwoSidedBar
import all JainFirst.ParityBarPaths
import all JainFirst.CurvedAInfinity

/-!
# Bar evaluation under strict maps of parity A∞ categories

A family of even linear maps on Homs that intertwines every positive-arity
operation acts on the two-sided bar complex by applying the maps to all factors.
This action preserves even cycles and commutes with evaluation. Consequently a
unit-in-image hypothesis passes forward whenever the comparison preserves unit
classes. No inverse map or surjectivity on bar homology is needed.
-/

public noncomputable section

open scoped DirectSum TensorProduct BigOperators
open TauCeti ReducedTensorWords

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v v' w

namespace JainFirst.AInfinityCategory.TwoSidedBar

private theorem map_coderiv {K M N : Type*} [CommRing K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (i : M →ₗ[K] N) (a : ReducedTensorWords K M →ₗ[K] M)
    (b : ReducedTensorWords K N →ₗ[K] N)
    (h : i ∘ₗ a = b ∘ₗ ReducedTensorWords.map (R := K) i) :
    ReducedTensorWords.map (R := K) i ∘ₗ coderiv K a =
      coderiv K b ∘ₗ ReducedTensorWords.map (R := K) i := by
  apply ReducedTensorWords.linearMap_ext
  intro n x
  simp only [LinearMap.comp_apply]
  rw [map_of_tprod, of_tprod_eq_subword K n.2, of_tprod_eq_subword K n.2,
    coderiv_subword K a x le_rfl, coderiv_subword K b _ le_rfl]
  simp only [map_sum, map_splice]
  apply Finset.sum_congr rfl
  intro p hp
  apply Finset.sum_congr rfl
  intro d hd
  congr 1
  have ht := LinearMap.congr_fun h (subword K x (0 + p) d)
  simpa only [LinearMap.comp_apply, map_subword] using ht

variable {K : Type w} [CommRing K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u, v', w} K O}
  (C : AInfinityCategory Q) (D : AInfinityCategory Q')
  (i : ∀ X Y, Q.hom X Y →ₗ[K] Q'.hom X Y)

private def edgeMap (L : Fin 3 → O) :
    BarPaths.Edges (Q := Q) L →ₗ[K] BarPaths.Edges (Q := Q') L :=
  LinearMap.pi fun e ↦ i (L e.1) (L e.2) ∘ₗ LinearMap.proj e

omit [CharP K 2] in
private theorem homMap_transport {P T : O × O} (h : P = T)
    (a : Q.hom P.1 P.2) :
    i T.1 T.2 (Q.π T.1 T.2 (Q.ι P.1 P.2 a)) =
      Q'.π T.1 T.2 (Q'.ι P.1 P.2 (i P.1 P.2 a)) := by
  subst T
  rw [Q.π_ι, Q'.π_ι]

omit [CharP K 2] in
private theorem edgeMap_edgeIn (L : Fin 3 → O) (e : Fin 3 × Fin 3)
    (a : BarPaths.EdgeHom (Q := Q) L e) :
    edgeMap i L (BarPaths.edgeIn L e a) = BarPaths.edgeIn L e (i _ _ a) := by
  ext e'
  by_cases h : e' = e
  · subst e'
    simp [edgeMap, BarPaths.edgeIn]
  · simp [edgeMap, BarPaths.edgeIn, Pi.single_eq_of_ne h]

omit [CharP K 2] in
private theorem map_word (L : Fin 3 → O) {n : ℕ} (hn : 0 < n)
    (p : Fin (n + 1) → Fin 3) (x : BarPaths.Tuple (Q := Q) L p) :
    ReducedTensorWords.map (R := K) (edgeMap i L) (BarPaths.word L hn p x) =
      BarPaths.word L hn p (fun j ↦ i _ _ (x j)) := by
  rw [BarPaths.word, map_of_tprod, BarPaths.word]
  congr 1
  apply MultilinearMap.congr_arg
  funext j
  exact edgeMap_edgeIn i L _ _

variable (hop : ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O)
    (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
    i (X 0) (X (Fin.last n)) (C.m n X x) = D.m n X (fun j ↦ i _ _ (x j)))

include hop in
private theorem taylor_natural (L : Fin 3 → O) :
    edgeMap i L ∘ₗ BarPaths.taylor C L =
      BarPaths.taylor D L ∘ₗ ReducedTensorWords.map (R := K) (edgeMap i L) := by
  apply ReducedTensorWords.linearMap_ext
  intro n x
  simp only [LinearMap.comp_apply, map_of_tprod, BarPaths.taylor,
    ReducedTensorWords.toModule_of, PiTensorProduct.lift.tprod,
    BarPaths.totalOperation, LinearMap.sum_apply, map_sum,
    LinearMap.compMultilinearMap_apply]
  apply Finset.sum_congr rfl
  intro p hp
  rw [edgeMap_edgeIn]
  exact congrArg (BarPaths.edgeIn L (p 0, p (Fin.last n.val)))
    (hop n.val n.2 (L ∘ p) (fun j ↦ (x j) (BarPaths.edge p j)))

/-- Apply a strict Hom comparison to every tensor factor of a two-sided bar word. -/
def mapChains (X A Y : O) : Chains (Q := Q) X A Y →ₗ[K] Chains (Q := Q') X A Y :=
  DirectSum.lmap fun n ↦ PiTensorProduct.map fun j ↦
    i ((label X A Y) ((path (n + 2)) j.castSucc))
      ((label X A Y) ((path (n + 2)) j.succ))

omit [CharP K 2] in
/-- On a pure bar word the comparison is the factorwise comparison. -/
theorem mapChains_pure (X A Y : O) {n : ℕ}
    (x : BarPaths.Tuple (Q := Q) (label X A Y) (path (n + 2))) :
    mapChains i X A Y (pure X A Y x) = pure X A Y (fun j ↦ i _ _ (x j)) := by
  simp only [mapChains, pure, DirectSum.lmap_lof, PiTensorProduct.map_tprod]

omit [CharP K 2] in
private theorem embed_mapChains (X A Y : O) :
    embed (Q := Q') X A Y ∘ₗ mapChains i X A Y =
      ReducedTensorWords.map (R := K) (edgeMap i (label X A Y)) ∘ₗ embed X A Y := by
  apply DirectSum.linearMap_ext K
  intro n
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change embed X A Y (mapChains i X A Y (pure X A Y x)) =
    ReducedTensorWords.map (R := K) (edgeMap i (label X A Y))
      (embed X A Y (pure X A Y x))
  simp only [mapChains_pure, embed_pure, map_word]

omit [CharP K 2] in
private theorem project_map (X A Y : O) :
    project (Q := Q') X A Y ∘ₗ ReducedTensorWords.map (R := K) (edgeMap i (label X A Y)) =
      mapChains i X A Y ∘ₗ project X A Y := by
  apply ReducedTensorWords.linearMap_ext
  intro n x
  simp only [LinearMap.comp_apply]
  rw [ReducedTensorWords.map_of_tprod]
  simp only [project, ReducedTensorWords.toModule_of]
  obtain ⟨n, hn⟩ := n
  rcases n with _ | (_ | n)
  · omega
  · simp [projectLength]
  · simp only [projectLength, PiTensorProduct.map_tprod,
      LinearMap.comp_apply, mapChains, DirectSum.lmap_lof]
    rfl

include hop in
/-- Factorwise comparison intertwines the two-sided bar differentials in all lengths. -/
theorem mapChains_chain (X A Y : O) :
    mapChains i X A Y ∘ₗ differential C X A Y =
      differential D X A Y ∘ₗ mapChains i X A Y := by
  have hn := map_coderiv (edgeMap i (label X A Y)) _ _
    (taylor_natural C D i hop (label X A Y))
  apply LinearMap.ext
  intro b
  calc
    mapChains i X A Y (differential C X A Y b) =
        project X A Y (ReducedTensorWords.map (R := K) (edgeMap i (label X A Y))
          (BarPaths.differential C (label X A Y) (embed X A Y b))) :=
      (LinearMap.congr_fun (project_map i X A Y) _).symm
    _ = project X A Y (BarPaths.differential D (label X A Y)
        (ReducedTensorWords.map (R := K) (edgeMap i (label X A Y)) (embed X A Y b))) :=
      congrArg (project X A Y) (LinearMap.congr_fun hn _)
    _ = differential D X A Y (mapChains i X A Y b) := by
      have he := LinearMap.congr_fun (embed_mapChains i X A Y) b
      simp only [LinearMap.comp_apply] at he
      rw [← he]
      rfl

include hop in
/-- Factorwise comparison commutes with bar evaluation. -/
theorem mapChains_evaluate (X A Y : O) :
    evaluate D X A Y ∘ₗ mapChains i X A Y = i X Y ∘ₗ evaluate C X A Y := by
  apply DirectSum.linearMap_ext K
  intro n
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change evaluate D X A Y (mapChains i X A Y (pure X A Y x)) =
    i X Y (evaluate C X A Y (pure X A Y x))
  simp only [mapChains_pure, evaluate_pure]
  have hD := D.m.extend_included (label X A Y ∘ path (n + 2))
    (fun j ↦ i _ _ (x j))
  have hC := C.m.extend_included (label X A Y ∘ path (n + 2)) x
  dsimp only [Function.comp_apply] at hD hC
  rw [hD, hC]
  have ho := hop (n + 2) (by omega) (label X A Y ∘ path (n + 2)) x
  dsimp only [Function.comp_apply] at ho
  rw [← ho]
  have he : (label X A Y (path (n + 2) 0),
      label X A Y (path (n + 2) (Fin.last (n + 2)))) = (X, Y) :=
    congrArg (fun p : Fin 3 × Fin 3 ↦ (label X A Y p.1, label X A Y p.2))
      (endLabels (n := n + 2) (by omega))
  exact (homMap_transport i he _).symm

variable (hgrade : ∀ (X Y : O) (p : ZMod 2) (a : Q.hom X Y),
    a ∈ (Q.grading X Y).piece p → i X Y a ∈ (Q'.grading X Y).piece p)

include hgrade in
omit [CharP K 2] in
/-- Factorwise comparison preserves the suspended parity of bar words. -/
theorem mapChains_mem_piece (X A Y : O) {p : ZMod 2} {b : Chains (Q := Q) X A Y}
    (hb : b ∈ chainPiece X A Y p) : mapChains i X A Y b ∈ chainPiece X A Y p := by
  induction hb using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨n, x, g, hx, hg, rfl⟩ := hz
    rw [mapChains_pure]
    exact Submodule.subset_span ⟨n, (fun j ↦ i _ _ (x j)), g,
      (fun j ↦ hgrade _ _ _ _ (hx j)), hg, rfl⟩
  | zero => simp
  | add a b ha hb ha' hb' => simpa only [map_add] using Submodule.add_mem _ ha' hb'
  | smul r a ha ha' => simpa only [map_smul] using Submodule.smul_mem _ r ha'

/-- The strict comparison takes an even closed bar chain to an even closed bar chain. -/
def mapEvenCycles (X A Y : O) : cyclesZero C X A Y →ₗ[K] cyclesZero D X A Y :=
  (mapChains i X A Y ∘ₗ (cyclesZero C X A Y).subtype).codRestrict _ fun b ↦ by
    refine ⟨mapChains_mem_piece i hgrade X A Y b.property.1, ?_⟩
    change mapChains i X A Y b.val ∈ LinearMap.ker (differential D X A Y)
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
      ← mapChains_chain C D i hop, LinearMap.comp_apply,
      LinearMap.mem_ker.mp b.property.2, map_zero]

include hop in
/-- Evaluation of a mapped even bar cycle is the image of its original evaluation. -/
theorem evaluate_mapEvenCycles (X A Y : O) (b : cyclesZero C X A Y) :
    (evaluateCycles D X A Y (mapEvenCycles C D i hop hgrade X A Y b) : Q'.hom X Y) =
      i X Y (evaluateCycles C X A Y b) := by
  change evaluate D X A Y (mapChains i X A Y b.val) = i X Y (evaluate C X A Y b.val)
  exact LinearMap.congr_fun (mapChains_evaluate C D i hop X A Y) b.val

include hop in
/-- The arity-one operation identity makes the strict Hom comparison a chain map. -/
theorem homMap_chain (X Y : O) :
    i X Y ∘ₗ C.m.differential X Y = D.m.differential X Y ∘ₗ i X Y := by
  apply LinearMap.ext
  intro a
  let x : ∀ j : Fin 1, Q.hom (![X, Y] j.castSucc) (![X, Y] j.succ) :=
    Fin.snoc (fun j ↦ j.elim0) a
  have h := hop 1 (by decide) ![X, Y] x
  change i X Y ((C.m 1 ![X, Y]).curryRight (fun j ↦ j.elim0) a) =
    (D.m 1 ![X, Y]).curryRight (fun j ↦ j.elim0) (i X Y a)
  rw [MultilinearMap.curryRight_apply, MultilinearMap.curryRight_apply]
  refine h.trans ?_
  apply MultilinearMap.congr_arg
  funext j
  obtain rfl := Fin.fin_one_eq_zero j
  rfl

/-- The induced map on the original total Hom cohomology. -/
def homCohomologyMap (X Y : O) : C.HomCohomology X Y →ₗ[K] D.HomCohomology X Y :=
  LinearMap.homologyMap (i X Y) (C.differential_sq X Y) (D.differential_sq X Y)
    (homMap_chain C D i hop X Y)

/-- The strict map on cycles of an original Hom complex. -/
def mapHomCycle {X Y : O} (a : C.Cycles X Y) : D.Cycles X Y :=
  ⟨i X Y a, LinearMap.mem_ker.mpr (by
    have hc := LinearMap.congr_fun (homMap_chain C D i hop X Y) a.val
    simp only [LinearMap.comp_apply, LinearMap.mem_ker.mp a.property, map_zero] at hc
    exact hc.symm)⟩

/-- On cycle classes the cohomology map is induced by the original strict Hom map. -/
theorem homCohomologyMap_class {X Y : O} (a : C.Cycles X Y) :
    homCohomologyMap C D i hop X Y (C.cohomologyClass X Y a) =
      D.cohomologyClass X Y (mapHomCycle C D i hop a) := by
  simp only [homCohomologyMap, LinearMap.homologyπ_apply, LinearMap.homologyMap_mk,
    mapHomCycle]

include hgrade in
/-- A strict comparison preserving unit classes transfers the unit-in-image hypothesis
forward. This uses mapped even cycle representatives, without a bar-homology inverse. -/
theorem unit_mem_image (U : C.CohomologicalUnits) (V : D.CohomologicalUnits) (A X : O)
    (hunit : homCohomologyMap C D i hop X X (U.unitClass X) = (V.unitClass X).val)
    (hsource : U.unitClass X ∈ Set.range (evaluateHomology C X A X)) :
    V.unitClass X ∈ Set.range (evaluateHomology D X A X) := by
  obtain ⟨z, hz⟩ := hsource
  obtain ⟨N, b, hb, hbz⟩ := exists_finite_cycle C X A X z
  refine ⟨homologyClass D X A X (mapEvenCycles C D i hop hgrade X A X b), ?_⟩
  apply Subtype.ext
  rw [evaluateHomology_class]
  have he : homCohomologyMap C D i hop X X
      (C.cohomologyClass X X (evaluateCycles C X A X b)) = (V.unitClass X).val := by
    rw [← evaluateHomology_class C X A X b, hbz, hz]
    exact hunit
  rw [homCohomologyMap_class] at he
  exact (congrArg (D.cohomologyClass X X)
    (Subtype.ext (evaluate_mapEvenCycles C D i hop hgrade X A X b))).trans he

end JainFirst.AInfinityCategory.TwoSidedBar

namespace JainFirst.Floer.V3

open JainFirst.AInfinityCategory
open JainFirst.AInfinityCategory.OneSidedTwistedComplex

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} {Q' : ParityLinearQuiver.{u, v', w} K O}
  (C : AInfinityCategory Q) (Cplus : AInfinityCategory Q')

/-- The BF5 criterion with unit-in-image on the original cohomologically unital category.
The forward comparison transfers generation; the reverse comparison supplies twisted
cohomological units. A strict Hom comparison transfers even bar-cycle representatives.
The existence of these comparisons and the strict model remains an explicit input. -/
theorem torusSplitGenerates_of_unit_mem_image_of_strictComparisons
    (U : C.CohomologicalUnits) (Uplus : Cplus.StrictUnits)
    (F : Cplus.ParityFunctor C)
    (hF : ∀ X Y, Function.Bijective (F.cohomologyMap X Y))
    (hObj : Function.Surjective F.obj)
    (G : C.ParityFunctor Cplus)
    (hG : ∀ X Y, Function.Bijective (G.cohomologyMap X Y))
    (i : ∀ X Y, Q.hom X Y →ₗ[K] Q'.hom X Y)
    (hop : ∀ (n : ℕ), 0 < n → ∀ (X : Fin (n + 1) → O)
      (x : ∀ j : Fin n, Q.hom (X j.castSucc) (X j.succ)),
      i (X 0) (X (Fin.last n)) (C.m n X x) = Cplus.m n X (fun j ↦ i _ _ (x j)))
    (hgrade : ∀ (X Y : O) (p : ZMod 2) (a : Q.hom X Y),
      a ∈ (Q.grading X Y).piece p → i X Y a ∈ (Q'.grading X Y).piece p)
    (hunit : ∀ X, TwoSidedBar.homCohomologyMap C Cplus i hop X X (U.unitClass X) =
      (Uplus.toCohomologicalUnits.unitClass X).val)
    (A : O) [∀ X, Module.Finite K (Q'.hom A X)]
    (hsource : ∀ X, U.unitClass X ∈ Set.range (TwoSidedBar.evaluateHomology C X A X)) :
    TorusSplitGenerates C (G.twistedCohomologicalUnitsOfStrictTarget hG Uplus) (F.obj A) := by
  apply torusSplitGenerates_of_unit_mem_image_of_surjective_strictModel Cplus C Uplus
    (G.twistedCohomologicalUnitsOfStrictTarget hG Uplus) F hF hObj A
  intro X
  exact TwoSidedBar.unit_mem_image C Cplus i hop hgrade U Uplus.toCohomologicalUnits
    A X (hunit X) (hsource X)

end JainFirst.Floer.V3
