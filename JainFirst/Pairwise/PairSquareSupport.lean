module

public import JainFirst.Pairwise.NativeVertexSwapIntegerDegrees
public import JainFirst.Pairwise.NativeCoefficientModuli
public import JainFirst.Floer.IsolatedStripCore
public import JainFirst.Topology.CutWeightedEnds
public import JainFirst.Analysis.CompactEscape
public import JainFirst.Pairwise.NativeTorusHemisphereWeights
public import JainFirst.Pairwise.TrineRoundPotential
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
import all JainFirst.Pairwise.NativeVertexSwapIntegerDegrees
import JainFirst.Pairwise.NativeSelectedStageChainClass
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripQuotientClass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import JainFirst.Native.StripShiftQuotientTopology
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Laurent support of a fixed-end square

Work class by class in the full labelled group. Use the complete middle-chord
sum and the original integral evaluation. No count of disc ends is needed.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set Filter Topology TopologicalSpace TauCeti
open scoped BigOperators Classical

namespace JainFirst.Pairwise.NativeTorusWeights

open Floer JainFirst.Topology.ProperRay NativeTrineWeights

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Floer.SplitProduct

namespace PairSquare

/-- The subspace topology always comes from the original orbit space. -/
abbrev Fibre {Y P : Type*} (idx : Y → Prop) (cl : Y → P) (A : P) :=
  ↥{u : Y | idx u ∧ cl u = A}

/-- The analytic inputs for index-two strips. In applications `seq` is a
sequence in one labelled class. A disc alternative identifies the actual
source classes eventually. No incidence number is attached to that limit.
The breaking alternative does not assume the class of the broken pair. -/
structure Ends {Y B P : Type*} [TopologicalSpace Y]
    (idx : Y → Prop) (cl : Y → P) (pair : B → P) (disc : P → Prop) where
  interior : ∀ A (u : ℕ → Fibre idx cl A) (x y : Fibre idx cl A),
    Tendsto u atTop (𝓝 x) → Tendsto u atTop (𝓝 y) → x = y
  charts : ∀ A, LocallyReal (Fibre idx cl A)
  broken : (ℕ → Y) → B → Prop
  unique : ∀ u i j, broken u i → broken u j → i = j
  separate : ∀ A (u : ℕ → Fibre idx cl A) i (x : Fibre idx cl A),
    broken (fun n ↦ (u n).val) i → ¬ Tendsto u atTop (𝓝 x)
  compact : ∀ A (seq : ℕ → Fibre idx cl A), ∃ σ : ℕ → ℕ, StrictMono σ ∧
    ((∃ x, Tendsto (seq ∘ σ) atTop (𝓝 x)) ∨
     (∃ i, broken (fun n ↦ (seq (σ n)).val) i) ∨
     ∃ C, disc C ∧ ∀ᶠ n in atTop, cl (seq (σ n)).val = C)
  neck : B → ℝ
  glue : B → ℝ → Y
  continuous : ∀ i, ContinuousOn (glue i) (Ioi (neck i))
  recovery : ∀ i R, neck i < R → idx (glue i R) ∧ cl (glue i R) = pair i
  converges : ∀ i (R : ℕ → ℝ), (∀ n, neck i < R n) →
    Tendsto R atTop atTop → broken (fun n ↦ glue i (R n)) i
  covers : ∀ u i, broken u i → ∀ T : ℝ, ∀ᶠ n in atTop,
    ∃ R, neck i < R ∧ T < R ∧ glue i R = u n

namespace Ends

variable {Y B P : Type*} [TopologicalSpace Y]
  {idx : Y → Prop} {cl : Y → P} {pair : B → P} {disc : P → Prop}
  (E : Ends idx cl pair disc) {A : P}

private def ray (i : {i // pair i = A}) (s : HalfRay) : Fibre idx cl A :=
  let R := E.neck i.val + 1 + s.val
  have h := E.recovery i.val R (by dsimp [R]; linarith [show 0 ≤ s.val from s.property])
  ⟨E.glue i.val R, h.1, h.2.trans i.property⟩

private theorem ray_continuous (i : {i // pair i = A}) :
    Continuous (E.ray i) := by
  refine Continuous.subtype_mk ((E.continuous i.val).comp_continuous
    (continuous_const.add continuous_subtype_val) ?_) _
  intro t
  change E.neck i.val < E.neck i.val + 1 + t.val
  linarith [show 0 ≤ t.val from t.property]

private theorem ray_limit (i : {i // pair i = A}) (s : ℕ → HalfRay)
    (hs : Tendsto (fun n ↦ (s n).val) atTop atTop) :
    E.broken (fun n ↦ (E.ray i (s n)).val) i.val := by
  apply E.converges i.val (fun n ↦ E.neck i.val + 1 + (s n).val)
  · intro n
    linarith [show 0 ≤ (s n).val from (s n).property]
  · refine tendsto_atTop.2 fun t ↦ ?_
    filter_upwards [hs.eventually (eventually_ge_atTop (t - (E.neck i.val + 1)))] with n hn
    exact sub_le_iff_le_add'.mp hn

private theorem ray_escape [SecondCountableTopology Y] (i : {i // pair i = A}) :
    EscapesCompacts (E.ray i) := by
  intro K hK
  obtain ⟨t, ht⟩ := JainFirst.Analysis.CompactEscape.exists_ray_bound_of_no_divergent_subsequence
    (E.ray i) (fun s hs σ hσ x ↦ E.separate A (E.ray i ∘ s ∘ σ) i.val x
      (E.ray_limit i (s ∘ σ) (hs.comp hσ.tendsto_atTop))) K hK
  exact ⟨t.val, fun u hu ↦ ht u hu⟩

private theorem ray_disjoint (i j : {i // pair i = A}) (hij : i ≠ j) :
    ∃ s t, Disjoint (oldTail (E.ray i) s) (oldTail (E.ray j) t) := by
  by_contra hn
  have meet (n : ℕ) : ∃ s t : HalfRay,
      (n : ℝ) < s.val ∧ (n : ℝ) < t.val ∧ E.ray i s = E.ray j t := by
    let a : HalfRay := ⟨n, Nat.cast_nonneg n⟩
    by_contra h
    apply hn
    refine ⟨a, a, Set.disjoint_left.mpr ?_⟩
    rintro x ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
    exact h ⟨s, t, hs, ht, he.symm⟩
  choose s t hs ht he using meet
  have tends (w : ℕ → HalfRay) (hw : ∀ n : ℕ, (n : ℝ) < (w n).val) :
      Tendsto (fun n ↦ (w n).val) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hw n).le) tendsto_natCast_atTop_atTop
  have h := E.ray_limit i s (tends s hs)
  rw [show (fun n ↦ (E.ray i (s n)).val) = (fun n ↦ (E.ray j (t n)).val) from
    funext fun n ↦ congrArg Subtype.val (he n)] at h
  exact hij (Subtype.ext (E.unique _ _ _ h (E.ray_limit j t (tends t ht))))

private theorem ray_exhaust (h : ¬ disc A) (u : ℕ → Fibre idx cl A) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ((∃ x, Tendsto (u ∘ σ) atTop (𝓝 x)) ∨
       ∃ i : {i // pair i = A}, ∀ t, ∀ᶠ k in atTop, u (σ k) ∈ oldTail (E.ray i) t) := by
  obtain ⟨σ, hσ, hu | ⟨i, hi⟩ | ⟨C, hC, hc⟩⟩ := E.compact A u
  · exact ⟨σ, hσ, .inl hu⟩
  · obtain ⟨n, R, hR, _, hr⟩ := (E.covers _ _ hi 0).exists
    have ha : pair i = A :=
      (E.recovery i R hR).2.symm.trans ((congrArg cl hr).trans (u (σ n)).property.2)
    refine ⟨σ, hσ, .inr ⟨⟨i, ha⟩, fun t ↦ ?_⟩⟩
    filter_upwards [E.covers _ _ hi (E.neck i + 1 + t.val)] with k hk
    obtain ⟨S, _, ht, hs⟩ := hk
    have hp : t.val < S - (E.neck i + 1) := by linarith
    refine ⟨⟨S - (E.neck i + 1), t.property.trans hp.le⟩, hp, Subtype.ext ?_⟩
    change E.glue i (E.neck i + 1 + (S - (E.neck i + 1))) = _
    rwa [show E.neck i + 1 + (S - (E.neck i + 1)) = S by linarith]
  · obtain ⟨n, hn⟩ := hc.exists
    have eq : A = C := (u (σ n)).property.2.symm.trans hn
    exact (h (eq.symm ▸ hC)).elim

include E in
/-- Each complete class without a possible attached disc contributes zero. -/
theorem parity [SecondCountableTopology Y] [Fintype B] (h : ¬ disc A) :
    ∑ _ : {i // pair i = A}, (1 : ZMod 2) = 0 := by
  let : T2Space (Fibre idx cl A) := by
    refine t2Space_iff_disjoint_nhds.2 fun x y hxy ↦ ?_
    by_contra hn
    have : (𝓝 x ⊓ 𝓝 y).NeBot := ⟨fun h ↦ hn (disjoint_iff.2 h)⟩
    obtain ⟨u, hu⟩ := exists_seq_tendsto (𝓝 x ⊓ 𝓝 y)
    exact hxy (E.interior A u x y (hu.mono_right inf_le_left) (hu.mono_right inf_le_right))
  exact JainFirst.Topology.cut_weighted_ends (E.charts A) (fun _ ↦ (1 : ZMod 2))
    (IsLocallyConstant.const 1) (fun _ ↦ 1) E.ray E.ray_continuous E.ray_escape
    (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) E.ray_disjoint (E.ray_exhaust h)

end Ends

/-- The two types of surviving exponent, with the sign of the Laurent weight. -/
def Allowed (e : Fin 3 → ℤ) : Prop :=
  (∃ i : Fin 3, ∀ j, e j = if j = i then -1 else 0) ∨
  (∃ i : Fin 3, ∀ j, e j = if j = i then 1 else -1)

local notation "P" => PolygonClass (TopCat.of TrineProduct) nativeLabels

/-- All possible single attachments, with both hemispheres retained. -/
def Minimal (A : P) : Prop :=
  (∃ v : Fin 3 × Bool, A = PolygonClass.disc (X := TopCat.of TrineProduct)
    nativeLabels true (nativeTorusHemisphereClass v)) ∨
  (∃ i : Fin 3, A = PolygonClass.disc (X := TopCat.of TrineProduct)
    nativeLabels false (trineDiagonalBasis i))

theorem Minimal.allowed {A : P} (h : Minimal A) : Allowed (-nativePolygonDegrees A) := by
  rcases h with ⟨v, rfl⟩ | ⟨i, rfl⟩
  · left
    refine ⟨v.1, fun j ↦ ?_⟩
    rw [Pi.neg_apply, nativePolygonDegrees_disc]
    change -nativeTorusDegrees (nativeTorusHemisphereClass v) j = _
    rw [nativeTorusDegrees_hemisphere]
    split <;> simp
  · right
    refine ⟨i, fun j ↦ ?_⟩
    rw [Pi.neg_apply, nativePolygonDegrees_disc]
    change -nativeTrineDoubleDegrees (trineDiagonalBasis i) j = _
    rw [nativeTrineDoubleDegrees_diagonalBasis]
    split <;> simp

/-- Laurent polynomials in the three independent variables. -/
abbrev Laurent := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)

def monomial (A : P) : Laurent := AddMonoidAlgebra.single (-nativePolygonDegrees A) 1

private theorem sum_supported {Y B : Type} [TopologicalSpace Y] [SecondCountableTopology Y] [Fintype B]
    {idx : Y → Prop} {cl : Y → P} {pair : B → P} (E : Ends idx cl pair Minimal)
    {e : Fin 3 → ℤ} (hne : ¬ Allowed e) :
    (∑ i, monomial (pair i)).coeff e = 0 := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  let S := Finset.univ.image pair
  have hs : ∀ i ∈ Finset.univ, pair i ∈ S := fun i hi ↦ Finset.mem_image_of_mem pair hi
  rw [← Finset.sum_fiberwise_of_maps_to' hs (fun A ↦ (monomial A).coeff e)]
  refine Finset.sum_eq_zero fun A _ ↦ ?_
  by_cases he : -nativePolygonDegrees A = e
  · have hA : ¬ Minimal A := fun h ↦ hne (he ▸ h.allowed)
    have h := E.parity hA
    rw [Finset.sum_subtype _ (p := fun i ↦ pair i = A) (by simp)]
    simpa only [monomial, AddMonoidAlgebra.coeff_single, he, Finsupp.single_eq_same] using h
  · exact Finset.sum_eq_zero fun _ _ ↦ Finsupp.single_eq_of_ne (Ne.symm he)

variable {D : StripData trineProductForm}

abbrev Chord (D : StripData trineProductForm) :=
  HamiltonianChord D (nativeLabels false) (nativeLabels true)

/-- In chronological order, with the intermediate chord part of the index. -/
abbrev Broken (a : Chord D) := Σ z : Chord D, IsolatedStrip a z × IsolatedStrip z a

def total {a : Chord D} (b : Broken a) : P :=
  b.2.1.val.polygonClass + b.2.2.val.polygonClass

/-- Columns are inputs. Every orbit contributes the negative of its degree
as exponent, so specializing the variables uses the inverse characters. -/
def differential (rigid : ∀ x y : Chord D, Fintype (IsolatedStrip x y)) :
    Matrix (Chord D) (Chord D) Laurent :=
  fun y x ↦
    letI := rigid x y
    ∑ q : IsolatedStrip x y, monomial q.val.polygonClass

theorem expand [Fintype (Chord D)] (rigid : ∀ x y : Chord D, Fintype (IsolatedStrip x y))
    (a : Chord D) :
    letI := rigid
    (differential rigid * differential rigid) a a = ∑ b : Broken a, monomial (total b) := by
  let := rigid
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_comm, Fintype.sum_prod_type]
  simp only [differential, Finset.sum_mul]
  simp only [Finset.mul_sum, total, monomial,
    AddMonoidAlgebra.single_mul_single, one_mul, map_add, neg_add]

open NativeInterface.V2 in
private theorem native_second (a : Chord D) : SecondCountableTopology (StripModuli a a) := by
  let : CompactSpace ChordInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  let : SecondCountableTopology (Strip D a a) :=
    TopologicalSpace.secondCountableTopology_induced _ _ (fun u : Strip D a a ↦ u.map)
  let : SecondCountableTopology {u : Strip D a a // u.Nonstationary} :=
    TopologicalSpace.secondCountableTopology_induced _ _ Subtype.val
  exact (IsOpenQuotientMap.of_isOpenMap_isQuotientMap
    (isOpenMap_stripPoint D a a) (isQuotientMap_stripPoint D a a)).secondCountableTopology

end PairSquare

open PairSquare

/-- The diagonal of the native fixed-end Laurent square is supported on
`Xᵢ⁻¹` and `Xᵢ/(XⱼXₖ)`. The assertion holds in particular at `M₊`.
No assertion about a disc count in the six remaining degrees is needed. -/
theorem pairSquare_degree_support {D : StripData trineProductForm}
    [Fintype (PairSquare.Chord D)]
    (rigid : ∀ x y : PairSquare.Chord D, Fintype (IsolatedStrip x y))
    (a : PairSquare.Chord D) (indexTwo : StripModuli a a → Prop)
    (ends : Ends indexTwo (fun q ↦ q.polygonClass) (total (a := a)) Minimal) :
    ∀ e ∈ ((differential rigid * differential rigid) a a).coeff.support, Allowed e := by
  let := rigid
  let := native_second a
  intro e he
  rw [expand rigid a, Finsupp.mem_support_iff] at he
  exact of_not_not fun h ↦ he (sum_supported ends h)

namespace PairSquare

variable {K : Type} [Field K] [CharP K 2] {D : StripData trineProductForm}

private def coefficient (x : Fin 3 → Kˣ) (e : Fin 3 → ℤ) : ZMod 2 →+ K where
  toFun c := ZMod.castHom (dvd_refl 2) K c * ∏ i, (x i).val ^ e i
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, add_mul]

private def evaluate (x : Fin 3 → Kˣ) : Laurent →+ K :=
  (Finsupp.liftAddHom (coefficient x)).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private theorem eval_single (x : Fin 3 → Kˣ) (e : Fin 3 → ℤ) (c : ZMod 2) :
    evaluate x (AddMonoidAlgebra.single e c) =
      ZMod.castHom (dvd_refl 2) K c * ∏ i, (x i).val ^ e i :=
  Finsupp.liftAddHom_apply_single (coefficient x) e c

private theorem moduli_ends {a b : Chord D} (q : StripModuli a b) :
    PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels q.polygonClass =
      NativeSelectedStageChain.chordEndChain a - NativeSelectedStageChain.chordEndChain b := by
  induction q using Quotient.inductionOn with
  | h u => exact NativeSelectedStageChain.strip_boundary u.val

/-- The two open weights are read only as a product on a closed pair. -/
private theorem eval_broken (x : Fin 3 → Kˣ) {a : Chord D} (b : Broken a) :
    evaluate x (monomial (total b)) =
      (nativeModuliWeight (fun i ↦ (x i)⁻¹) b.2.1.val : K) *
      (nativeModuliWeight (fun i ↦ (x i)⁻¹) b.2.2.val : K) := by
  have hc : PolygonClass.boundary (X := TopCat.of TrineProduct) nativeLabels (total b) = 0 := by
    rw [total, map_add, moduli_ends, moduli_ends, sub_add_sub_cancel, sub_self]
  have hw : nativePolygonWeight (fun i ↦ (x i)⁻¹) (total b) =
      ∏ i, (x i)⁻¹ ^ nativePolygonDegrees (total b) i :=
    congrArg Additive.toMul (nativePolygonEvaluation_eq_degrees_closed _ _ hc)
  unfold nativeModuliWeight
  rw [← Units.val_mul, ← nativePolygonWeight_add]
  change evaluate x (monomial (total b)) =
    (nativePolygonWeight (fun i ↦ (x i)⁻¹) (total b) : K)
  rw [hw, monomial, eval_single, map_one, one_mul]
  simp only [Fin.prod_univ_three, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val,
    Pi.neg_apply, zpow_neg, inv_zpow]

/-- The original weighted matrix on all chords, with inverse incident units. -/
def weighted (rigid : ∀ a b : Chord D, Fintype (IsolatedStrip a b)) (x : Fin 3 → Kˣ) :
    Matrix (Chord D) (Chord D) K :=
  fun b a ↦
    letI := rigid a b
    ∑ u : IsolatedStrip a b, (nativeModuliWeight (fun i ↦ (x i)⁻¹) u.val : K)

private theorem eval_diagonal [Fintype (Chord D)]
    (rigid : ∀ a b : Chord D, Fintype (IsolatedStrip a b)) (a : Chord D) (x : Fin 3 → Kˣ) :
    evaluate x ((differential rigid * differential rigid) a a) =
      (weighted rigid x * weighted rigid x) a a := by
  let := rigid
  rw [expand rigid a, map_sum, Fintype.sum_sigma, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_comm (weighted rigid x a z), Fintype.sum_prod_type]
  simp only [weighted, Finset.sum_mul]
  simp only [Finset.mul_sum, eval_broken]

private def inverseExp (i j : Fin 3) : ℤ := if j = i then -1 else 0
private def ratioExp (i j : Fin 3) : ℤ := if j = i then 1 else -1

private theorem decompose (q : Laurent) (h : ∀ e ∈ q.coeff.support, Allowed e) :
    q = (∑ i, AddMonoidAlgebra.single (inverseExp i) (q.coeff (inverseExp i))) +
        (∑ i, AddMonoidAlgebra.single (ratioExp i) (q.coeff (ratioExp i))) := by
  ext e
  by_cases he : Allowed e
  · rcases he with ⟨i, hi⟩ | ⟨i, hi⟩
    · have eq : e = inverseExp i := funext hi
      subst e
      fin_cases i <;> simp [Fin.sum_univ_three,
        show ∀ i j, inverseExp i = inverseExp j ↔ i = j by decide,
        show ∀ i j, ratioExp i ≠ inverseExp j by decide]
    · have eq : e = ratioExp i := funext hi
      subst e
      fin_cases i <;> simp [Fin.sum_univ_three,
        show ∀ i j, ratioExp i = ratioExp j ↔ i = j by decide,
        show ∀ i j, inverseExp i ≠ ratioExp j by decide]
  · have hinv (i) : inverseExp i ≠ e := fun hi ↦ he (hi ▸ Or.inl ⟨i, fun _ ↦ rfl⟩)
    have hrat (i) : ratioExp i ≠ e := fun hi ↦ he (hi ▸ Or.inr ⟨i, fun _ ↦ rfl⟩)
    have hz : q.coeff e = 0 := not_ne_iff.mp fun hn ↦ he (h e (Finsupp.mem_support_iff.mpr hn))
    simp [hinv, hrat, hz]

end PairSquare

/-- The same six binary coefficients work for every assignment of
nonzero weights to the three slots of the selected datum. -/
theorem pairSquare_six_terms {D : StripData trineProductForm}
    [Fintype (PairSquare.Chord D)]
    (rigid : ∀ x y : PairSquare.Chord D, Fintype (IsolatedStrip x y))
    (a : PairSquare.Chord D) (indexTwo : StripModuli a a → Prop)
    (ends : Ends indexTwo (fun q ↦ q.polygonClass) (total (a := a)) Minimal) :
    ∃ c d : Fin 3 → ZMod 2, ∀ (K : Type) [Field K] [CharP K 2] (x : Fin 3 → Kˣ),
      (weighted rigid x * weighted rigid x) a a =
        let f := ZMod.castHom (dvd_refl 2) K
        f (c 0) / x 0 + f (c 1) / x 1 + f (c 2) / x 2 +
          f (d 0) * x 0 / ((x 1 : K) * x 2) + f (d 1) * x 1 / ((x 0 : K) * x 2) +
          f (d 2) * x 2 / ((x 0 : K) * x 1) := by
  let q := (differential rigid * differential rigid) a a
  refine ⟨fun i ↦ q.coeff (inverseExp i), fun i ↦ q.coeff (ratioExp i), ?_⟩
  intro K _ _ x
  conv_lhs =>
    rw [← eval_diagonal]
    change evaluate x q
    rw [decompose q (pairSquare_degree_support rigid a indexTwo ends)]
  simp [Fin.sum_univ_three, Fin.prod_univ_three, eval_single, inverseExp, ratioExp,
    div_eq_mul_inv, mul_inv_rev]
  ring

end JainFirst.Pairwise.NativeTorusWeights
