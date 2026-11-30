module

public import JainFirst.PaperFaithful.Pearl.CountedPSSRetraction
public import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# What the counted retraction premise asserts

`Pearl.CappedCountedPSSRetraction w P F` quantifies over arbitrary finite generator types,
arbitrary bases and abstract `MapFamily` configuration families. This module determines
its mathematical content when the source `P` has zero differential (the case of both
literal local sources, by Gate 5's `LocalComplexCanonical`):

* `cappedCountedPSSRetraction_iff_of_d_eq_zero`: the predicate holds exactly when every
  piece `F.X p` is finite dimensional and each `P.X p` embeds linearly into `F.homology p`.

So the premise is a lower bound on the homology of the target and nothing more. In
particular it does not certify that any family comes from PSS solutions.

**Warning.** The direction `←` is proved by `cappedCountedPSSRetraction_of_strict`, which
inhabits the predicate with *indicator* families (`indicatorFamily`): one configuration of
class `0` for each entry `1` of a `0/1` matrix. These are not moduli spaces and have no
realization theorem. They are a negative control showing that the predicate is blind to
provenance; they must not be used to discharge Gate 6.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open JainFirst.Floer JainFirst.PaperFaithful.Pearl

namespace JainFirst.Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Necessity

variable {Λ : Type} [AddCommMonoid Λ] (w : Λ →+ Additive Kˣ)
  {P F : FloerTensor.PeriodicComplex K}

/-- The counted retraction gives finite bases, hence finite-dimensional pieces. -/
theorem finite_pieces_of_cappedCountedPSSRetraction
    (h : CappedCountedPSSRetraction w P F) (p : ZMod 2) :
    Module.Finite K (P.X p) ∧ Module.Finite K (F.X p) := by
  obtain ⟨GP, GF, fp, ff, D, -, -⟩ := h
  have := fp p
  have := ff p
  exact ⟨Module.Finite.of_basis (D.pearlBasis p), Module.Finite.of_basis (D.chordBasis p)⟩

/-- The counted retraction gives an injective map on homology in each parity. -/
theorem homology_injection_of_cappedCountedPSSRetraction
    (h : CappedCountedPSSRetraction w P F) (p : ZMod 2) :
    ∃ f : P.homology p →ₗ[K] F.homology p, Function.Injective f := by
  obtain ⟨GP, GF, fp, ff, D, hf, hc⟩ := h
  let := fp
  let := ff
  exact ⟨(homologyMap (D.chainForward hf _ hc) p).hom,
    (D.homologyMap_forward_leftInverse hf _ hc p).injective⟩

/-- For a zero-differential source the homology is the piece itself. -/
def homologyEquivOfDZero (hP : ∀ i j, P.d i j = 0) (p : ZMod 2) :
    P.homology p ≃ₗ[K] P.X p :=
  (ShortComplex.HomologyData.ofZeros (P.sc p) (hP _ _) (hP _ _)).left.homologyIso.toLinearEquiv

end Necessity

section Indicator

variable {Λ : Type} [AddCommMonoid Λ]

/-- An abstract configuration family with exactly one configuration, of class `0`, from
`i` to `j` when `r i j` holds, and none otherwise. It presents the `0/1` matrix of `r`.
It is **not** a moduli space; see the module warning. -/
def indicatorFamily {I J : Type} (r : I → J → Prop) : MapFamily I J Λ where
  moduli i j := {_u : Unit // r i j}
  relClass _ _ _ := 0

theorem indicatorFamily_finiteFibres {I J : Type} (r : I → J → Prop) :
    (indicatorFamily (Λ := Λ) r).FiniteFibres :=
  fun i j ↦ show Finite {_u : Unit // r i j} from inferInstance

/-- The class count of an indicator fibre. -/
theorem modTwoClassCount_indicator (Q : Prop) [Decidable Q] [Finite {_u : Unit // Q}] :
    modTwoClassCount (fun _ : {_u : Unit // Q} ↦ (0 : Λ)) = if Q then 1 else 0 := by
  rw [modTwoClassCount]
  rw [Subsingleton.elim (Fintype.ofFinite {_u : Unit // Q}) (Subtype.fintype _)]
  by_cases hQ : Q
  · let : Unique {_u : Unit // Q} := ⟨⟨⟨(), hQ⟩⟩, fun _ ↦ Subtype.ext rfl⟩
    rw [Fintype.sum_unique, AddMonoidAlgebra.one_def]
    simp [hQ]
  · have : IsEmpty {_u : Unit // Q} := ⟨fun u ↦ hQ u.2⟩
    rw [Fintype.sum_empty]
    simp [hQ]

variable {R : Type} [CommRing R]

/-- Every matrix entry of an indicator family is `1` or `0`, whatever the specialization. -/
theorem indicatorFamily_basedMap_entry {I J : Type} [Fintype J] (r : I → J → Prop)
    [∀ i j, Decidable (r i j)] (φ : AddMonoidAlgebra (ZMod 2) Λ →+* R)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (bM : Module.Basis I R M) (bN : Module.Basis J R N) (i : I) (j : J) :
    bN.repr ((indicatorFamily (Λ := Λ) r).basedMap (indicatorFamily_finiteFibres r) φ bM bN
      (bM i)) j = if r i j then 1 else 0 := by
  rw [MapFamily.basedMap_entry]
  change φ (modTwoClassCount (fun _ : {_u : Unit // r i j} ↦ (0 : Λ))) = _
  rw [modTwoClassCount_indicator]
  split_ifs <;> simp

end Indicator

section Strict

/-- Degreewise linear maps forming a strict retraction (`Ψ Φ = 𝟙`, zero homotopy) of a
complex into `F`, with `Φ` landing in cycles and `Ψ` killing boundaries. -/
structure StrictPieceRetraction (P F : FloerTensor.PeriodicComplex K) where
  fwd : ∀ p, P.X p →ₗ[K] F.X p
  rev : ∀ p, F.X p →ₗ[K] P.X p
  fwd_d : ∀ i j x, (F.d i j).hom (fwd i x) = 0
  rev_d : ∀ i j x, rev j ((F.d i j).hom x) = 0
  rev_fwd : ∀ p x, rev p (fwd p x) = x

namespace StrictPieceRetraction

variable {P F : FloerTensor.PeriodicComplex K} (S : StrictPieceRetraction P F)

theorem fwd_injective (p : ZMod 2) : Function.Injective (S.fwd p) :=
  Function.LeftInverse.injective (S.rev_fwd p)

/-- The splitting `F.X p ≅ P.X p × ker Ψ`. -/
def splitEquiv (p : ZMod 2) : F.X p ≃ₗ[K] P.X p × LinearMap.ker (S.rev p) where
  toFun x := (S.rev p x, ⟨x - S.fwd p (S.rev p x), by
    rw [LinearMap.mem_ker, map_sub, S.rev_fwd, sub_self]⟩)
  invFun y := S.fwd p y.1 + y.2
  map_add' x y := by
    ext
    · simp
    · simp only [map_add, Prod.snd_add, Submodule.coe_add]
      abel
  map_smul' c x := by
    ext
    · simp
    · simp [smul_sub]
  left_inv x := by simp
  right_inv y := by
    have h2 : S.rev p y.2 = 0 := LinearMap.mem_ker.mp y.2.2
    ext
    · simp [S.rev_fwd, h2]
    · simp [S.rev_fwd, h2]

theorem splitEquiv_symm_apply (p : ZMod 2) (y : P.X p × LinearMap.ker (S.rev p)) :
    (S.splitEquiv p).symm y = S.fwd p y.1 + y.2 := rfl

include S in
theorem finite_source [∀ p, Module.Finite K (F.X p)] (p : ZMod 2) : Module.Finite K (P.X p) :=
  FiniteDimensional.of_injective (S.fwd p) (S.fwd_injective p)

/-- Pearl-side index type (a chosen basis of `P.X p`). -/
abbrev PearlIndex (p : ZMod 2) : Type := Module.Free.ChooseBasisIndex K (P.X p)

/-- Kernel index type (a chosen basis of `ker Ψ`). -/
abbrev KerIndex (p : ZMod 2) : Type := Module.Free.ChooseBasisIndex K (LinearMap.ker (S.rev p))

/-- The chosen pearl basis. -/
def pearlBasis (p : ZMod 2) : Module.Basis (PearlIndex (P := P) p) K (P.X p) :=
  Module.Free.chooseBasis K (P.X p)

/-- The adapted chord basis: `Φ` of the pearl basis followed by a basis of `ker Ψ`. -/
def chordBasis (p : ZMod 2) :
    Module.Basis (PearlIndex (P := P) p ⊕ S.KerIndex p) K (F.X p) :=
  ((pearlBasis p).prod (Module.Free.chooseBasis K (LinearMap.ker (S.rev p)))).map
    (S.splitEquiv p).symm

theorem chordBasis_inl (p : ZMod 2) (i : PearlIndex (P := P) p) :
    S.chordBasis p (Sum.inl i) = S.fwd p (pearlBasis p i) := by
  rw [chordBasis, Module.Basis.map_apply, splitEquiv_symm_apply,
    Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd]
  simp

theorem chordBasis_inr (p : ZMod 2) (k : S.KerIndex p) :
    S.chordBasis p (Sum.inr k) = (Module.Free.chooseBasis K (LinearMap.ker (S.rev p)) k : F.X p) := by
  rw [chordBasis, Module.Basis.map_apply, splitEquiv_symm_apply,
    Module.Basis.prod_apply_inr_fst, Module.Basis.prod_apply_inr_snd]
  simp

theorem rev_chordBasis_inr (p : ZMod 2) (k : S.KerIndex p) :
    S.rev p (S.chordBasis p (Sum.inr k)) = 0 := by
  rw [chordBasis_inr]
  exact LinearMap.mem_ker.mp (Module.Free.chooseBasis K (LinearMap.ker (S.rev p)) k).2

variable {Λ : Type} [AddCommMonoid Λ]

/-- The abstract indicator presentation of the strict retraction. Not geometric. -/
def indicatorData : PSSRetractionData (R := K) (Λ := Λ) P F (fun p ↦ PearlIndex (P := P) p)
    (fun p ↦ PearlIndex (P := P) p ⊕ S.KerIndex p) where
  pearlBasis p := pearlBasis p
  chordBasis p := S.chordBasis p
  forward _ := indicatorFamily fun i j ↦ j = Sum.inl i
  reverse _ := indicatorFamily fun j i ↦ j = Sum.inl i
  pearlHomotopy _ _ := indicatorFamily fun _ _ ↦ False

theorem indicatorData_finiteFibres : (S.indicatorData (Λ := Λ)).FiniteFibres :=
  ⟨fun _ ↦ indicatorFamily_finiteFibres _, fun _ ↦ indicatorFamily_finiteFibres _,
    fun _ _ ↦ indicatorFamily_finiteFibres _⟩

variable [∀ p, Module.Finite K (F.X p)] [∀ p, Module.Finite K (P.X p)]
  (φ : AddMonoidAlgebra (ZMod 2) Λ →+* K)

theorem indicatorData_forward (p : ZMod 2) :
    (S.indicatorData (Λ := Λ)).forwardMap S.indicatorData_finiteFibres φ p =
      ModuleCat.ofHom (S.fwd p) := by
  classical
  apply ModuleCat.hom_ext
  rw [PSSRetractionData.forwardMap, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  apply (pearlBasis p).ext
  intro i
  apply (S.chordBasis p).repr.injective
  ext j
  have he := indicatorFamily_basedMap_entry (Λ := Λ) (fun i j ↦ j = Sum.inl i) φ
    (pearlBasis p) (S.chordBasis p) i j
  refine he.trans ?_
  rw [← chordBasis_inl, Module.Basis.repr_self, Finsupp.single_apply]
  by_cases hj : j = Sum.inl i
  · simp [hj]
  · simp [hj, Ne.symm hj]

omit [∀ p, Module.Finite K (F.X p)] in
theorem indicatorData_reverse (p : ZMod 2) :
    (S.indicatorData (Λ := Λ)).reverseMap S.indicatorData_finiteFibres φ p =
      ModuleCat.ofHom (S.rev p) := by
  classical
  apply ModuleCat.hom_ext
  rw [PSSRetractionData.reverseMap, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
  apply (S.chordBasis p).ext
  intro j
  apply (pearlBasis p).repr.injective
  ext i
  have he := indicatorFamily_basedMap_entry (Λ := Λ) (fun j i ↦ j = Sum.inl i) φ
    (S.chordBasis p) (pearlBasis p) j i
  refine he.trans ?_
  rcases j with i' | k
  · rw [chordBasis_inl, S.rev_fwd, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hi : i' = i
    · simp [hi]
    · simp [hi]
  · rw [rev_chordBasis_inr, map_zero]
    simp

omit [∀ p, Module.Finite K (F.X p)] in
theorem indicatorData_pearlHomotopy (p q : ZMod 2) :
    (S.indicatorData (Λ := Λ)).pearlHomotopyMap S.indicatorData_finiteFibres φ p q = 0 := by
  classical
  apply ModuleCat.hom_ext
  rw [PSSRetractionData.pearlHomotopyMap, ModuleCat.hom_ofHom]
  apply (pearlBasis p).ext
  intro i
  apply (pearlBasis q).repr.injective
  ext j
  have he := indicatorFamily_basedMap_entry (Λ := Λ) (fun _ _ ↦ False) φ
    (pearlBasis p) (pearlBasis q) i j
  refine he.trans ?_
  simp

end StrictPieceRetraction

variable {Λ : Type} [AddCommMonoid Λ] (w : Λ →+ Additive Kˣ)
  {P F : FloerTensor.PeriodicComplex K}

/-- **Negative control / content theorem.** A strict degreewise retraction of a
zero-differential complex into a complex with finite-dimensional pieces inhabits the counted
retraction predicate, through abstract indicator families. -/
theorem cappedCountedPSSRetraction_of_strict (hP : ∀ i j, P.d i j = 0)
    [∀ p, Module.Finite K (F.X p)] (S : StrictPieceRetraction P F) :
    CappedCountedPSSRetraction w P F := by
  classical
  have : ∀ p, Module.Finite K (P.X p) := S.finite_source
  let φ := FloerCountData.weightSpecialization w
  refine ⟨fun p ↦ StrictPieceRetraction.PearlIndex (P := P) p,
    fun p ↦ StrictPieceRetraction.PearlIndex (P := P) p ⊕ S.KerIndex p,
    fun p ↦ inferInstance, fun p ↦ inferInstance,
    S.indicatorData (Λ := Λ), S.indicatorData_finiteFibres, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [S.indicatorData_forward, S.indicatorData_forward, hP, Limits.zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact S.fwd_d i j x
  · intro i j
    rw [S.indicatorData_reverse, S.indicatorData_reverse, hP, Limits.comp_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (S.rev_d i j x).symm
  · intro i j _
    exact S.indicatorData_pearlHomotopy φ i j
  · intro i
    have h0 : S.indicatorData.pearlHomotopyMap S.indicatorData_finiteFibres φ = 0 := by
      funext p q
      exact S.indicatorData_pearlHomotopy φ p q
    rw [h0, map_zero, map_zero, zero_add, zero_add, S.indicatorData_forward,
      S.indicatorData_reverse]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact S.rev_fwd i x

/-- From injections of the source pieces into the target homology, build a strict
degreewise retraction. -/
theorem nonempty_strictPieceRetraction [∀ p, Module.Finite K (F.X p)]
    (ι : ∀ p, P.X p →ₗ[K] F.homology p) (hι : ∀ p, Function.Injective (ι p)) :
    Nonempty (StrictPieceRetraction P F) := by
  have key : ∀ p : ZMod 2, ∃ (f : P.X p →ₗ[K] F.X p) (g : F.X p →ₗ[K] P.X p),
      (∀ x, (F.d p (p + 1)).hom (f x) = 0) ∧
      (∀ i, i + 1 = p → ∀ y, g ((F.d i p).hom y) = 0) ∧ ∀ x, g (f x) = x := by
    intro p
    have hn : (ComplexShape.up (ZMod 2)).next p = p + 1 :=
      (ComplexShape.up _).next_eq' (ComplexShape.up_mk p (p + 1) rfl)
    let Z := LinearMap.ker (F.d p (p + 1)).hom
    obtain ⟨f₀, hf₀⟩ := Module.projective_lifting_property (F.moduleCatKerHomologyClass hn) (ι p)
      (F.moduleCatKerHomologyClass_surjective hn)
    obtain ⟨ψ, hψ⟩ := (ι p).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (hι p))
    obtain ⟨pr, hpr⟩ := Z.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype Z)
    refine ⟨Z.subtype ∘ₗ f₀, ψ ∘ₗ F.moduleCatKerHomologyClass hn ∘ₗ pr, fun x ↦ (f₀ x).2, ?_, ?_⟩
    · intro i hi y
      have hp : (ComplexShape.up (ZMod 2)).prev p = i :=
        (ComplexShape.up _).prev_eq' (ComplexShape.up_mk i p hi)
      have hz : (F.d i p).hom y ∈ Z := by
        rw [LinearMap.mem_ker]
        exact F.d_comp_d_apply i p (p + 1) y
      have hprz : pr ((F.d i p).hom y) = ⟨_, hz⟩ := by
        have := LinearMap.congr_fun hpr (⟨_, hz⟩ : Z)
        simpa using this
      have hcls : F.moduleCatKerHomologyClass hn (⟨_, hz⟩ : Z) = 0 := by
        rw [F.moduleCatKerHomologyClass_eq_moduleCatHomologyClass hn,
          F.moduleCatHomologyClass_eq_zero_iff hn _ _ hp]
        exact ⟨y, rfl⟩
      change ψ (F.moduleCatKerHomologyClass hn (pr ((F.d i p).hom y))) = 0
      rw [hprz, hcls, map_zero]
    · intro x
      have hprf : pr (Z.subtype (f₀ x)) = f₀ x := LinearMap.congr_fun hpr (f₀ x)
      have hclsf : F.moduleCatKerHomologyClass hn (f₀ x) = ι p x := LinearMap.congr_fun hf₀ x
      change ψ (F.moduleCatKerHomologyClass hn (pr (Z.subtype (f₀ x)))) = x
      rw [hprf, hclsf]
      exact LinearMap.congr_fun hψ x
  choose f g hf hg hgf using key
  refine ⟨⟨f, g, ?_, ?_, hgf⟩⟩
  · intro i j x
    by_cases hij : i + 1 = j
    · subst hij
      exact hf i x
    · rw [F.shape i j hij]
      rfl
  · intro i j x
    by_cases hij : i + 1 = j
    · exact hg j i hij x
    · rw [F.shape i j hij]
      exact map_zero _

/-- **Content of the counted retraction premise.** For a zero-differential source, the
predicate holds exactly when the target pieces are finite dimensional and each source piece
embeds into the target homology of the same parity. The families witnessing `←` are the
abstract indicator families above; they carry no geometric provenance. -/
theorem cappedCountedPSSRetraction_iff_of_d_eq_zero (hP : ∀ i j, P.d i j = 0) :
    CappedCountedPSSRetraction w P F ↔
      (∀ p, Module.Finite K (F.X p)) ∧
        ∀ p, ∃ f : P.X p →ₗ[K] F.homology p, Function.Injective f := by
  constructor
  · intro h
    refine ⟨fun p ↦ (finite_pieces_of_cappedCountedPSSRetraction w h p).2, fun p ↦ ?_⟩
    obtain ⟨f, hf⟩ := homology_injection_of_cappedCountedPSSRetraction w h p
    exact ⟨f ∘ₗ (homologyEquivOfDZero hP p).symm.toLinearMap,
      hf.comp (homologyEquivOfDZero hP p).symm.injective⟩
  · rintro ⟨hF, hι⟩
    choose ι hι using hι
    obtain ⟨S⟩ := nonempty_strictPieceRetraction ι hι
    exact cappedCountedPSSRetraction_of_strict w hP S

/-- **Negative control.** A zero-differential finite complex is counted-retracted onto itself
by abstract indicator families, with no geometric input at all. -/
theorem cappedCountedPSSRetraction_self (hP : ∀ i j, P.d i j = 0)
    [∀ p, Module.Finite K (P.X p)] : CappedCountedPSSRetraction w P P :=
  (cappedCountedPSSRetraction_iff_of_d_eq_zero w hP).2
    ⟨inferInstance, fun p ↦ ⟨(homologyEquivOfDZero hP p).symm.toLinearMap,
      (homologyEquivOfDZero hP p).symm.injective⟩⟩

end Strict

end JainFirst.Unconditional.PSS
