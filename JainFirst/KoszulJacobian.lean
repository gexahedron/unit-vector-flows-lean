module

public import JainFirst.Floer.Cards.TorusAlgebraJacobian
public import JainFirst.KoszulJacobianRegular
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The Koszul complex of the logarithmic equations

Over a field `k` of characteristic two let `S = k[zᵢ^{±1}]` and `fᵢ = zᵢ - qᵢ zᵢ⁻¹`. The Koszul
complex `K(f) = Λ^•(S^ι)` has differential `d e_J = ∑_{i ∈ J} fᵢ e_{J ∖ i}`, with no signs in
characteristic two. Coefficient families `Finset ι → S` model `Λ^•(S^ι)`; the degree of `e_K`
is the cardinality of `K`.

Since the `fᵢ` form a regular sequence (`JainFirst.Koszul.logarithmicEquation_regular`), the
complex is acyclic in positive degrees and its degree-zero cohomology is
`S ⧸ (fᵢ) = LaurentJacobian q`. Folding the degrees modulo two gives the two-periodic Laurent
complex `koszulComplex q`. Its even cohomology is the Laurent Jacobian and its odd cohomology
vanishes, which is the card `HasLaurentJacobian (koszulComplex q) q`.
-/

@[expose] public noncomputable section

open CategoryTheory Finset JainFirst.EquatorJacobian

universe u

namespace JainFirst.Koszul

section Graded

variable {R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι] {f : ι → R}

/-- A coefficient family is homogeneous of degree `n` if it is supported on sets of
cardinality `n`. -/
def IsHomogeneous (n : ℕ) (x : Finset ι → R) : Prop := ∀ K, K.card ≠ n → x K = 0

/-- The homogeneous component of degree `n`. -/
def homogeneousPart (n : ℕ) (x : Finset ι → R) : Finset ι → R :=
  fun K ↦ if K.card = n then x K else 0

omit [Fintype ι] in
theorem partialDiff_homogeneousPart (U : Finset ι) (n : ℕ) (x : Finset ι → R) :
    partialDiff f U (homogeneousPart (n + 1) x) = homogeneousPart n (partialDiff f U x) := by
  ext K
  simp only [partialDiff_apply, homogeneousPart]
  split_ifs with hK
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hK, ite_eq_left rfl]
  · refine sum_eq_zero fun i hi ↦ ?_
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2, ite_eq_right (by omega), mul_zero]

/-- **Graded Koszul acyclicity.** For a regular sequence in characteristic two, every
homogeneous Koszul cycle of positive degree `n + 1` is the boundary of a homogeneous family
of degree `n + 2`. -/
theorem exists_homogeneous_of_isCycle (h2 : (2 : R) = 0)
    (hreg : ∀ (U : Finset ι) (m : ι), m ∉ U → ∀ s : R, f m * s ∈ spanOf f U → s ∈ spanOf f U)
    {n : ℕ} {x : Finset ι → R} (hx : IsHomogeneous (n + 1) x)
    (hd : partialDiff f univ x = 0) :
    ∃ y, IsHomogeneous (n + 2) y ∧ partialDiff f univ y = x := by
  obtain ⟨y, -, hy⟩ := exists_partialDiff_eq h2 hreg univ (x := x)
    (fun K hK ↦ absurd (subset_univ K) hK) hd (by rw [hx ∅ (by simp)]; exact zero_mem _)
  refine ⟨homogeneousPart (n + 2) y, fun K hK ↦ ite_eq_right hK, ?_⟩
  rw [partialDiff_homogeneousPart, hy]
  ext K
  simp only [homogeneousPart]
  split_ifs with hK
  · rfl
  · exact (hx K hK).symm

/-- In degree zero the boundaries are exactly the multiples of `e_∅` by elements of `(f)`. -/
theorem single_empty_mem_range_iff (h2 : (2 : R) = 0)
    (hreg : ∀ (U : Finset ι) (m : ι), m ∉ U → ∀ s : R, f m * s ∈ spanOf f U → s ∈ spanOf f U)
    (r : R) :
    (∃ y, partialDiff f univ y = Pi.single ∅ r) ↔ r ∈ spanOf f univ := by
  constructor
  · rintro ⟨y, hy⟩
    have := congrFun hy ∅
    rw [Pi.single_eq_same] at this
    rw [← this]
    exact partialDiff_empty_mem univ y
  · intro hr
    obtain ⟨y, -, hy⟩ := exists_partialDiff_eq h2 hreg univ (x := Pi.single ∅ r)
      (fun K hK ↦ absurd (subset_univ K) hK) (partialDiff_single_empty _ _) (by simpa using hr)
    exact ⟨y, hy⟩

end Graded

section Periodic

variable {R ι : Type u} [CommRing R] [DecidableEq ι] [Fintype ι] (f : ι → R)

/-- The coefficient families of parity `p`, the terms of the folded Koszul complex. -/
def paritySubmodule (R ι : Type u) [CommRing R] (p : ZMod 2) : Submodule R (Finset ι → R) where
  carrier := {x | ∀ K : Finset ι, (K.card : ZMod 2) ≠ p → x K = 0}
  add_mem' hx hy K hK := by simp [hx K hK, hy K hK]
  zero_mem' _ _ := rfl
  smul_mem' c x hx K hK := by simp [hx K hK]

omit [DecidableEq ι] [Fintype ι] in
/-- The projection onto the coefficients of parity `p`. -/
def parityProj (p : ZMod 2) (x : Finset ι → R) : Finset ι → R :=
  fun K ↦ if (K.card : ZMod 2) = p then x K else 0

private theorem two_eq_zero_zmod : (2 : ZMod 2) = 0 := rfl

omit [Fintype ι] in
private theorem card_cast_insert {i : ι} {K : Finset ι} (hi : i ∉ K) (p : ZMod 2) :
    ((insert i K).card : ZMod 2) = p ↔ (K.card : ZMod 2) = p + 1 := by
  rw [card_insert_of_notMem hi, Nat.cast_succ]
  constructor <;> intro h
  · linear_combination h - two_eq_zero_zmod
  · linear_combination h + two_eq_zero_zmod

omit [DecidableEq ι] [Fintype ι] in
theorem parityProj_mem (p : ZMod 2) (x : Finset ι → R) :
    parityProj p x ∈ paritySubmodule R ι p :=
  fun _ hK ↦ ite_eq_right hK

omit [DecidableEq ι] [Fintype ι] in
theorem parityProj_of_mem {p : ZMod 2} {x : Finset ι → R} (hx : x ∈ paritySubmodule R ι p) :
    parityProj p x = x := by
  ext K
  simp only [parityProj]
  split_ifs with hK
  · rfl
  · exact (hx K hK).symm

omit [Fintype ι] in
theorem partialDiff_parityProj (U : Finset ι) (p : ZMod 2) (x : Finset ι → R) :
    partialDiff f U (parityProj (p + 1) x) = parityProj p (partialDiff f U x) := by
  ext K
  simp only [partialDiff_apply, parityProj]
  split_ifs with hK
  · refine sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_left ((card_cast_insert (mem_sdiff.mp hi).2 _).mpr (by
      linear_combination hK - two_eq_zero_zmod))]
  · refine sum_eq_zero fun i hi ↦ ?_
    rw [ite_eq_right, mul_zero]
    rw [card_cast_insert (mem_sdiff.mp hi).2]
    intro h
    exact hK (by linear_combination h + two_eq_zero_zmod)

omit [Fintype ι] in
theorem partialDiff_mem_parity (U : Finset ι) {p : ZMod 2} {x : Finset ι → R}
    (hx : x ∈ paritySubmodule R ι p) : partialDiff f U x ∈ paritySubmodule R ι (p + 1) := by
  intro K hK
  rw [partialDiff_apply]
  refine sum_eq_zero fun i hi ↦ ?_
  rw [hx _ (fun h ↦ hK ((card_cast_insert (mem_sdiff.mp hi).2 p).mp h)), mul_zero]

/-- The Koszul differential from parity `p` to parity `p + 1`. -/
def parityDiff (p : ZMod 2) : paritySubmodule R ι p →ₗ[R] paritySubmodule R ι (p + 1) :=
  (partialDiff f univ).restrict fun _ hx ↦ partialDiff_mem_parity f univ hx

@[simp]
theorem coe_parityDiff (p : ZMod 2) (x : paritySubmodule R ι p) :
    (parityDiff f p x : Finset ι → R) = partialDiff f univ x :=
  rfl

/-- The Koszul complex folded into a two-periodic complex: the even and odd exterior powers
with the Koszul differential in both directions. -/
def periodicComplex (h2 : (2 : R) = 0) : CochainComplex (ModuleCat.{u} R) (ZMod 2) :=
  CochainComplex.of (fun p ↦ ModuleCat.of R (paritySubmodule R ι p))
    (fun p ↦ ModuleCat.ofHom (parityDiff f p)) fun p ↦ by
      ext x
      exact congrFun (partialDiff_partialDiff h2 univ (x : Finset ι → R)) _

variable (h2 : (2 : R) = 0)
  (hreg : ∀ (U : Finset ι) (m : ι), m ∉ U → ∀ s : R, f m * s ∈ spanOf f U → s ∈ spanOf f U)

theorem periodic_prev_zero : (ComplexShape.up (ZMod 2)).prev 0 = 1 := by
  rw [CochainComplex.prev]
  rfl

theorem periodic_next_zero : (ComplexShape.up (ZMod 2)).next 0 = 1 := by
  rw [CochainComplex.next]
  rfl

theorem periodic_prev_one : (ComplexShape.up (ZMod 2)).prev 1 = 0 := by
  rw [CochainComplex.prev]
  rfl

theorem periodic_next_one : (ComplexShape.up (ZMod 2)).next 1 = 0 := by
  rw [CochainComplex.next]
  rfl

theorem periodicComplex_d (p : ZMod 2) :
    (periodicComplex f h2).d p (p + 1) = ModuleCat.ofHom (parityDiff f p) := by
  exact CochainComplex.of_d (X := fun p ↦ ModuleCat.of R (paritySubmodule R ι p))
    (d := fun p ↦ ModuleCat.ofHom (parityDiff f p)) p

theorem periodicComplex_d_zero_one :
    ((periodicComplex f h2).d 0 1).hom = parityDiff f 0 :=
  congrArg ModuleCat.Hom.hom (periodicComplex_d f h2 0)

theorem periodicComplex_d_one_zero :
    ((periodicComplex f h2).d 1 0).hom = parityDiff f 1 :=
  congrArg ModuleCat.Hom.hom (periodicComplex_d f h2 1)

include hreg in
/-- The odd cohomology of the folded Koszul complex of a regular sequence vanishes. -/
theorem periodicComplex_exactAt_one : (periodicComplex f h2).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 0 1 0 periodic_prev_one periodic_next_one,
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  change ((periodicComplex f h2).d 1 0).hom x = 0 at hx
  rw [periodicComplex_d_one_zero] at hx
  change paritySubmodule R ι 1 at x
  have hx' : partialDiff f univ (x : Finset ι → R) = 0 := congrArg Subtype.val hx
  obtain ⟨y, -, hy⟩ := exists_partialDiff_eq h2 hreg univ (x := (x : Finset ι → R))
    (fun K hK ↦ absurd (subset_univ K) hK) hx' (by
      rw [x.2 ∅ (by simp)]
      exact zero_mem _)
  refine ⟨(⟨parityProj 0 y, parityProj_mem 0 y⟩ : paritySubmodule R ι 0), ?_⟩
  change ((periodicComplex f h2).d 0 1).hom _ = x
  rw [periodicComplex_d_zero_one]
  apply Subtype.ext
  change partialDiff f univ (parityProj (1 + 1) y) = _
  rw [partialDiff_parityProj, hy, parityProj_of_mem x.2]

include hreg in
/-- The odd cohomology of the folded Koszul complex of a regular sequence is zero. -/
theorem subsingleton_periodicComplex_homology_one :
    Subsingleton ((periodicComplex f h2).homology 1) :=
  ModuleCat.subsingleton_of_isZero
    ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp
      (periodicComplex_exactAt_one f h2 hreg))

/-- The short complex computing even cohomology. -/
abbrev evenShortComplex := (periodicComplex f h2).sc' 1 0 1

/-- The coefficient family underlying an even cycle. -/
def evenCycleCoe : LinearMap.ker (evenShortComplex f h2).g.hom →ₗ[R] (Finset ι → R) :=
  (paritySubmodule R ι 0).subtype ∘ₗ (LinearMap.ker (evenShortComplex f h2).g.hom).subtype

/-- Evaluation at `e_∅` of an even cycle, modulo `(f)`. -/
def emptyCoefficient :
    LinearMap.ker (evenShortComplex f h2).g.hom →ₗ[R] R ⧸ spanOf f univ :=
  (spanOf f univ).mkQ ∘ₗ LinearMap.proj (R := R) (φ := fun _ : Finset ι ↦ R) ∅ ∘ₗ
    evenCycleCoe f h2

theorem emptyCoefficient_apply (z : LinearMap.ker (evenShortComplex f h2).g.hom) :
    emptyCoefficient f h2 z = Submodule.Quotient.mk (evenCycleCoe f h2 z ∅) :=
  rfl

theorem partialDiff_evenCycleCoe (z : LinearMap.ker (evenShortComplex f h2).g.hom) :
    partialDiff f univ (evenCycleCoe f h2 z) = 0 := by
  have h := LinearMap.mem_ker.mp z.2
  change ((periodicComplex f h2).d 0 1).hom _ = 0 at h
  rw [periodicComplex_d_zero_one] at h
  exact congrArg Subtype.val h

theorem emptyCoefficient_surjective : Function.Surjective (emptyCoefficient f h2) := by
  intro r
  obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective _ r
  have hmem : (Pi.single ∅ r : Finset ι → R) ∈ paritySubmodule R ι 0 := fun K hK ↦ by
    rw [Pi.single_apply, ite_eq_right]
    rintro rfl
    exact hK (by simp)
  let v : (evenShortComplex f h2).X₂ := (⟨Pi.single ∅ r, hmem⟩ : paritySubmodule R ι 0)
  have hker : v ∈ LinearMap.ker (evenShortComplex f h2).g.hom := by
    rw [LinearMap.mem_ker]
    change ((periodicComplex f h2).d 0 1).hom _ = 0
    rw [periodicComplex_d_zero_one]
    exact Subtype.ext (partialDiff_single_empty _ _)
  refine ⟨⟨_, hker⟩, ?_⟩
  rw [emptyCoefficient_apply]
  change Submodule.Quotient.mk ((Pi.single ∅ r : Finset ι → R) ∅) = _
  rw [Pi.single_eq_same]
  rfl

include hreg in
theorem ker_emptyCoefficient :
    LinearMap.ker (emptyCoefficient f h2) =
      LinearMap.range (evenShortComplex f h2).moduleCatToCycles := by
  apply le_antisymm
  · intro z hz
    have hz0 : evenCycleCoe f h2 z ∅ ∈ spanOf f univ := by
      rwa [LinearMap.mem_ker, emptyCoefficient_apply, Submodule.Quotient.mk_eq_zero] at hz
    obtain ⟨y, -, hy⟩ := exists_partialDiff_eq h2 hreg univ (x := evenCycleCoe f h2 z)
      (fun K hK ↦ absurd (subset_univ K) hK) (partialDiff_evenCycleCoe f h2 z) hz0
    refine ⟨(⟨parityProj 1 y, parityProj_mem 1 y⟩ : paritySubmodule R ι 1), ?_⟩
    apply Subtype.ext
    change ((periodicComplex f h2).d 1 0).hom _ = (show paritySubmodule R ι 0 from z.1)
    rw [periodicComplex_d_one_zero]
    apply Subtype.ext
    change partialDiff f univ (parityProj (0 + 1) y) = evenCycleCoe f h2 z
    have hz' : evenCycleCoe f h2 z ∈ paritySubmodule R ι 0 := (show paritySubmodule R ι 0 from z.1).2
    rw [partialDiff_parityProj, hy, parityProj_of_mem hz']
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, emptyCoefficient_apply, Submodule.Quotient.mk_eq_zero]
    change partialDiff f univ (show paritySubmodule R ι 1 from y : Finset ι → R) ∅ ∈ _
    exact partialDiff_empty_mem _ _

/-- **Even cohomology of the folded Koszul complex.** For a regular sequence in
characteristic two, the even cohomology is `R ⧸ (f)`. -/
def periodicComplexHomologyZeroEquiv :
    (periodicComplex f h2).homology 0 ≃ₗ[R] R ⧸ spanOf f univ :=
  ((periodicComplex f h2).homologyIsoSc' 1 0 1 periodic_prev_zero periodic_next_zero ≪≫
      (evenShortComplex f h2).moduleCatHomologyIso).toLinearEquiv.trans
    ((Submodule.quotEquivOfEq _ _ (ker_emptyCoefficient f h2 hreg).symm).trans
      ((emptyCoefficient f h2).quotKerEquivOfSurjective (emptyCoefficient_surjective f h2)))

end Periodic

end JainFirst.Koszul

namespace JainFirst.Floer

open JainFirst.Koszul

variable {k ι : Type} [Field k] [CharP k 2] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem two_eq_zero_laurent : (2 : Laurent ι k) = 0 := by
  rw [← map_ofNat (algebraMap k (Laurent ι k)) 2, CharTwo.two_eq_zero, map_zero]

variable (ι) in
/-- The two-periodic Koszul complex of the logarithmic equations `zᵢ - qᵢ zᵢ⁻¹` over the
Laurent ring: the even and odd exterior powers of `S^ι` with the Koszul differential. -/
def koszulComplex (q : ι → k) : LaurentTorusComplex ι k :=
  periodicComplex (logarithmicEquation q) two_eq_zero_laurent

/-- The `ℤ`-graded Koszul complex of the logarithmic equations is acyclic in positive degrees:
every homogeneous cycle of degree `n + 1` bounds a homogeneous family of degree `n + 2`. -/
theorem exists_logarithmicKoszul_boundary {q : ι → k} (hq : ∀ i, q i ≠ 0) {n : ℕ}
    {x : Finset ι → Laurent ι k} (hx : IsHomogeneous (n + 1) x)
    (hd : partialDiff (logarithmicEquation q) univ x = 0) :
    ∃ y, IsHomogeneous (n + 2) y ∧ partialDiff (logarithmicEquation q) univ y = x :=
  exists_homogeneous_of_isCycle two_eq_zero_laurent (logarithmicEquation_regular hq) hx hd

/-- In degree zero of the `ℤ`-graded Koszul complex the boundaries are `laurentCriticalIdeal q`
times `e_∅`, so its degree-zero cohomology is the Laurent Jacobian. -/
theorem logarithmicKoszul_degreeZero_boundary_iff {q : ι → k} (hq : ∀ i, q i ≠ 0)
    (r : Laurent ι k) :
    (∃ y, partialDiff (logarithmicEquation q) univ y = Pi.single ∅ r) ↔
      r ∈ laurentCriticalIdeal q := by
  rw [single_empty_mem_range_iff two_eq_zero_laurent (logarithmicEquation_regular hq),
    spanOf_logarithmicEquation_univ]

/-- The odd cohomology of the Koszul complex vanishes. -/
theorem subsingleton_koszulComplex_homology_one {q : ι → k} (hq : ∀ i, q i ≠ 0) :
    Subsingleton ((koszulComplex ι q).homology 1) :=
  subsingleton_periodicComplex_homology_one _ two_eq_zero_laurent
    (logarithmicEquation_regular hq)

/-- The even cohomology of the Koszul complex is the Laurent Jacobian. -/
def koszulComplexHomologyZeroEquiv {q : ι → k} (hq : ∀ i, q i ≠ 0) :
    (koszulComplex ι q).homology 0 ≃ₗ[Laurent ι k] LaurentJacobian q :=
  (periodicComplexHomologyZeroEquiv _ two_eq_zero_laurent
      (logarithmicEquation_regular hq)).trans
    (Submodule.quotEquivOfEq _ _ (spanOf_logarithmicEquation_univ q))

/-- The Koszul complex of the logarithmic equations satisfies the Laurent Jacobian card. -/
theorem hasLaurentJacobian_koszulComplex {q : ι → k} (hq : ∀ i, q i ≠ 0) :
    HasLaurentJacobian (koszulComplex ι q) q :=
  ⟨⟨koszulComplexHomologyZeroEquiv hq⟩, subsingleton_koszulComplex_homology_one hq⟩

end JainFirst.Floer
