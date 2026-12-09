module

public import JainFirst.StripCompatibleVariation
public import JainFirst.StripRegularityCokernel
public import JainFirst.RegularFredholmLevelSet
public import JainFirst.EvaluationTransversality
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Universal surjectivity and generic regularity from compatible strip variations

The analytic argument is factored into explicit inputs: the state operator is Fredholm;
its continuous annihilators have continuous integral representatives; a dense set of points
localizes target-time cutoffs; and smooth compactly supported compatible variations are approximated
in the target by parameter directions. No universal-surjectivity hypothesis is assumed in the
surjectivity theorem. The compatible cutoff is constructed in `StripCompatibleVariation`.

The last results construct implicit charts for the universal zero set and apply the existing
Sard--Smale engine. To apply them to actual strips one must construct the Sobolev and
compatible-structure charts and verify the explicitly stated representation and lift inputs.
Finite smoothness must exceed the nonnegative Fredholm index; `C¹` suffices at index zero.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.UREG

variable {E P F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace P] [CompleteSpace F] in
/-- A Fredholm state operator and parameter directions have surjective sum if their common
continuous annihilator is zero. Only the state operator is assumed Fredholm. -/
theorem surjective_coprod_of_annihilator {A : E →L[ℝ] F} {B : P →L[ℝ] F}
    (hA : A.IsFredholm)
    (h : ∀ ℓ : F →L[ℝ] ℝ, (∀ x, ℓ (A x) = 0) → (∀ p, ℓ (B p) = 0) → ℓ = 0) :
    Surjective (A.coprod B) := by
  let : IsClosed (A.range : Set F) := hA.isClosed_range
  let : FiniteDimensional ℝ (F ⧸ A.range) := hA.finite_coker
  let q : F →L[ℝ] F ⧸ A.range := A.range.mkQL
  let C : P →ₗ[ℝ] F ⧸ A.range := (q.comp B).toLinearMap
  have hC : C.range = ⊤ := by
    apply (Subspace.dualAnnihilator_inj).1
    rw [Submodule.dualAnnihilator_top]
    apply (Submodule.eq_bot_iff _).2
    intro φ hφ
    have hzero : (LinearMap.toContinuousLinearMap φ).comp q = 0 := by
      apply h
      · intro x
        change φ (A.range.mkQ (A x)) = 0
        have hx : A.range.mkQ (A x) = 0 :=
          (Submodule.Quotient.mk_eq_zero A.range).2 (LinearMap.mem_range_self A.toLinearMap x)
        rw [hx, map_zero]
      · intro p
        exact ((Submodule.mem_dualAnnihilator φ).1 hφ) _ (LinearMap.mem_range_self C p)
    apply LinearMap.ext
    intro y
    obtain ⟨v, rfl⟩ := A.range.mkQ_surjective y
    exact DFunLike.congr_fun hzero v
  apply (ContinuousLinearMap.parameterToCoker_surjective_iff_coprod_surjective A B).1
  intro y
  obtain ⟨p, hp⟩ := (LinearMap.range_eq_top.1 hC) y
  exact ⟨p, by simpa [C, q, ContinuousLinearMap.parameterToCoker_apply] using hp⟩

section Pairing

variable {S X V : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [MeasurableSpace S] [OpensMeasurableSpace S] {μ : Measure S} [μ.IsOpenPosMeasure]
  [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [CompleteSpace E] [CompleteSpace P] [CompleteSpace F] in
/-- Universal surjectivity from a dense set of regular points and realizable compatible
cutoffs. The two analytic premises are integral representation of state annihilators and
approximation of compatible test terms by the range of the parameter derivative.
They are ordinary explicit hypotheses, not theorem-valued structure fields. -/
theorem surjective_universal_of_compatibleVariations
    {A : E →L[ℝ] F} {B : P →L[ℝ] F} (hA : A.IsFredholm)
    (eval : F → S → V) {σ : SymplecticForm V} {J : X → AlmostComplexStructure V}
    {n : ℕ∞} (hJ : ContDiff ℝ n fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap)
    (hJω : ∀ x, σ.Invariant (J x)) {u : S → X} {w : S → V}
    (hu : Continuous u) (hw : Continuous w) {G : Set S} (hG : Dense G)
    (hJ₀ : ∀ z ∈ G, σ.Tames (J (u z))) (hw₀ : ∀ z ∈ G, w z ≠ 0)
    (hinj : ∀ z ∈ G, (𝓝 (u z)).comap u ≤ 𝓝 z)
    (hrep : ∀ ℓ : F →L[ℝ] ℝ, (∀ x, ℓ (A x) = 0) →
      ∃ η : S → V →L[ℝ] ℝ, Continuous η ∧ ∀ y, ℓ y = ∫ z, η z (eval y z) ∂μ)
    (happrox : ∀ Y : X → V →L[ℝ] V, ContDiff ℝ n Y → HasCompactSupport Y →
      (∀ x, (Y x : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J x)) →
      ∃ y : F, eval y =ᵐ[μ] (fun z ↦ Y (u z) (w z)) ∧ y ∈ closure (range B)) :
    Surjective (A.coprod B) := by
  apply surjective_coprod_of_annihilator hA
  intro ℓ hℓA hℓB
  obtain ⟨η, hη, hηrep⟩ := hrep ℓ hℓA
  have hℓzero : closure (range B) ⊆ {y | ℓ y = 0} :=
    closure_minimal (by rintro _ ⟨p, rfl⟩; exact hℓB p)
      (isClosed_eq ℓ.continuous continuous_const)
  have hz : ∀ z ∈ G, η z = 0 := by
    intro z hz
    apply eq_zero_of_forall_mem_compatibleTangentSpace_integral_eq_zero (μ := μ)
      hJ hJω (hJ₀ z hz) (Eventually.of_forall fun z ↦ hu.continuousAt)
      (Eventually.of_forall fun z ↦ hw.continuousAt)
      (Eventually.of_forall fun z ↦ hη.continuousAt) (hinj z hz) (hw₀ z hz)
      (W := univ) univ_mem
    intro Y hY hYc _ hYJ
    obtain ⟨y, hy, hyB⟩ := happrox Y hY hYc hYJ
    rw [← hℓzero hyB, hηrep]
    exact integral_congr_ae (hy.mono fun z hz ↦ congrArg (η z) hz.symm)
  have hηzero : ∀ z, η z = 0 := by
    have hs : closure G ⊆ {z | η z = 0} :=
      closure_minimal hz (isClosed_eq hη continuous_const)
    intro z
    exact hs (hG z)
  ext y
  simp [hηrep, hηzero]

end Pairing

section FloerStrip

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [CompleteSpace E] [CompleteSpace P] [CompleteSpace F] in
/-- The universal linearization at a nonstationary coordinate Floer strip is onto once
its state operator is Fredholm, its state annihilators have continuous integral
representatives, and admissible parameter directions approximate the compatible test
terms. Regular-point density and cutoff detection are proved, not assumed. -/
theorem surjective_floer_stripUniversal
    {A : E →L[ℝ] F} {B : P →L[ℝ] F} (hA : A.IsFredholm)
    (eval : F → (ℝ × ℝ) → V) {σ : SymplecticForm V}
    {J : ℝ × V → AlmostComplexStructure V} {u : ℝ × ℝ → V} {xm xp : ℝ → V}
    {T : Set ℝ} (hT : IsOpen T) (hTc : IsPreconnected T) {n : ℕ∞}
    (hJ : ContDiff ℝ n fun p ↦ LinearMap.toContinuousLinearMap (J p).toLinearMap)
    (hn : 1 ≤ n) (hJσ : ∀ p, σ.Invariant (J p))
    (hJ₀ : ∀ z ∈ univ ×ˢ T, σ.Tames (J (z.2, u z))) {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ 2 (uncurry H)) (hu : ContDiffOn ℝ 2 u (univ ×ˢ T))
    (hF : ∀ z ∈ univ ×ˢ T, σ.floerOperator
      (fun z x ↦ LinearMap.toContinuousLinearMap (J (z.2, x)).toLinearMap)
      (fun _ _ ↦ 0) (fun z ↦ H z.2) u z = 0)
    (hne : ∃ z ∈ univ ×ˢ T, fderiv ℝ u z stdComplexLineReal ≠ 0)
    (hxm : ContinuousOn xm T) (hxp : ContinuousOn xp T)
    (hm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot T)
    (hp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop T)
    (hrep : ∀ ℓ : F →L[ℝ] ℝ, (∀ x, ℓ (A x) = 0) →
      ∃ η : ℝ × ℝ → V →L[ℝ] ℝ, ContinuousOn η (univ ×ˢ T) ∧
        ∀ y, ℓ y = ∫ z in univ ×ˢ T, η z (eval y z))
    (happrox : ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ n Y → HasCompactSupport Y →
      tsupport Y ⊆ T ×ˢ univ →
      (∀ p, (Y p : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J p)) →
      ∃ y : F, eval y =ᵐ[volume.restrict (univ ×ˢ T)] (fun z ↦ Y (z.2, u z)
        (fderiv ℝ u z stdComplexLineImag - σ.hamiltonianVectorField (H z.2) (u z))) ∧
        y ∈ closure (range B)) :
    Surjective (A.coprod B) := by
  apply surjective_coprod_of_annihilator hA
  intro ℓ hℓA hℓB
  obtain ⟨η, hη, hηrep⟩ := hrep ℓ hℓA
  have hℓzero : closure (range B) ⊆ {y | ℓ y = 0} :=
    closure_minimal (by rintro _ ⟨p, rfl⟩; exact hℓB p)
      (isClosed_eq ℓ.continuous continuous_const)
  have hηzero : EqOn η 0 (univ ×ˢ T) := by
    apply eqOn_zero_of_floer_stripVariations hT hTc hJ hn hJσ hJ₀ hH hu hF hne hη
      hxm hxp hm hp
    intro Y hY hYc hYT hYJ
    obtain ⟨y, hy, hyB⟩ := happrox Y hY hYc hYT hYJ
    rw [← hℓzero hyB, hηrep]
    exact integral_congr_ae (hy.mono fun z hz ↦ congrArg (η z) hz.symm)
  ext y
  rw [hηrep]
  calc
    (∫ z in univ ×ˢ T, η z (eval y z)) = ∫ _z in univ ×ˢ T, (0 : ℝ) :=
      setIntegral_congr_fun (isOpen_univ.prod hT).measurableSet fun z hz ↦ by
        rw [hηzero hz]
        rfl
    _ = 0 := by simp

end FloerStrip

/-- A universal Fredholm equation whose common continuous annihilators vanish has a genuine
implicit chart at every solution. Its inverse is `C^k` at the origin with derivative the
kernel inclusion. This supplies the local Banach submanifold without assuming a chart. -/
theorem exists_universal_zeroChart {f : E × P → F} {c : F} {z : E × P} {k : ℕ∞ω}
    (hk : 1 ≤ k) (hf : ContDiffAt ℝ k f z) (hz : f z = c)
    (hA : ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E P)).IsFredholm)
    (hann : ∀ ℓ : F →L[ℝ] ℝ,
      (∀ x, ℓ ((fderiv ℝ f z) (x, 0)) = 0) →
      (∀ p, ℓ ((fderiv ℝ f z) (0, p)) = 0) → ℓ = 0) :
    ∃ e : OpenPartialHomeomorph {v // f v = c} (fderiv ℝ f z).ker,
      (⟨z, hz⟩ : {v // f v = c}) ∈ e.source ∧ 0 ∈ e.target ∧
      e ⟨z, hz⟩ = 0 ∧
      ContDiffAt ℝ k (fun v ↦ (e.symm v).1) 0 ∧
      HasStrictFDerivAt (fun v ↦ (e.symm v).1) (fderiv ℝ f z).ker.subtypeL 0 := by
  let T := fderiv ℝ f z
  let A := T.comp (ContinuousLinearMap.inl ℝ E P)
  let B := T.comp (ContinuousLinearMap.inr ℝ E P)
  have hcop : A.coprod B = T := ContinuousLinearMap.coprod_comp_inl_inr T
  have hs : Surjective (A.coprod B) := surjective_coprod_of_annihilator hA hann
  have hker := hA.closedComplemented_ker_coprod hs
  rw [hcop] at hs hker
  have hstrict : HasStrictFDerivAt f T z :=
    (hf.of_le hk).hasStrictFDerivAt_fderiv one_ne_zero
  let e := levelSetChart hstrict (LinearMap.range_eq_top.2 hs) hker hz
  exact ⟨e, mem_levelSetChart_source hstrict _ hker hz,
    mem_levelSetChart_target hstrict _ hker hz, levelSetChart_apply_self hstrict _ hker hz,
    contDiffAt_coe_levelSetChart_symm hstrict hf _ hker hz,
    hasStrictFDerivAt_coe_levelSetChart_symm hstrict _ hker hz⟩

/-- Sard--Smale for a local universal equation, with universal surjectivity derived from
annihilator detection. The designated solution locus can be a Sobolev chart domain. -/
theorem residual_regular_of_annihilator [SecondCountableTopology (E × P)]
    {f : E × P → F} {U : Set (E × P)} {c : F} {k : ℕ∞ω}
    (hcont : ∀ z ∈ U, f z = c → ContDiffAt ℝ k f z)
    (hFred : ∀ z ∈ U, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E P)).IsFredholm)
    (hann : ∀ z ∈ U, f z = c → ∀ ℓ : F →L[ℝ] ℝ,
      (∀ x, ℓ ((fderiv ℝ f z) (x, 0)) = 0) →
      (∀ p, ℓ ((fderiv ℝ f z) (0, p)) = 0) → ℓ = 0)
    (hk : ∀ z ∈ U, f z = c →
      (((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E P)).index.toNat + 1 : ℕ) ≤ k) :
    ∀ᶠ p in residual P, IsRegularParameterOn f U c p := by
  apply JainFirst.residual_isRegularParameterOn_of_fredholm hcont hFred _ hk
  intro z hz hc
  have hs := surjective_coprod_of_annihilator
    (B := (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ E P))
    (hFred z hz hc) (hann z hz hc)
  rwa [ContinuousLinearMap.coprod_comp_inl_inr] at hs

/-- Countably many chart equations have a common dense residual set of regular
parameters. Smoothness orders and designated solution loci may vary with the chart. -/
theorem dense_residual_regular_charts [SecondCountableTopology (E × P)]
    {ι : Type*} [Countable ι] {f : ι → E × P → F} {U : ι → Set (E × P)}
    {c : ι → F} {k : ι → ℕ∞ω}
    (hcont : ∀ j z, z ∈ U j → f j z = c j → ContDiffAt ℝ (k j) (f j) z)
    (hFred : ∀ j z, z ∈ U j → f j z = c j →
      ((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ E P)).IsFredholm)
    (hann : ∀ j z, z ∈ U j → f j z = c j → ∀ ℓ : F →L[ℝ] ℝ,
      (∀ x, ℓ ((fderiv ℝ (f j) z) (x, 0)) = 0) →
      (∀ p, ℓ ((fderiv ℝ (f j) z) (0, p)) = 0) → ℓ = 0)
    (hk : ∀ j z, z ∈ U j → f j z = c j →
      (((fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ E P)).index.toNat + 1 : ℕ) ≤
        k j) :
    (∀ᶠ p in residual P, ∀ j, IsRegularParameterOn (f j) (U j) (c j) p) ∧
      Dense {p | ∀ j, IsRegularParameterOn (f j) (U j) (c j) p} :=
  JainFirst.dense_residual_forall fun j ↦
    residual_regular_of_annihilator (hcont j) (hFred j) (hann j) (hk j)

/-- On a residual set the fibre is a `C^k` manifold of the state Fredholm index, with smooth
inclusion; a negative index gives the empty fibre. No compactness is needed. -/
theorem residual_regular_levelSets_of_annihilator [SecondCountableTopology (E × P)]
    {f : E × P → F} {c : F} {k : ℕ∞ω} {i : ℤ} (hf : ContDiff ℝ k f)
    (hFred : ∀ z, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E P)).IsFredholm ∧
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E P)).index = i)
    (hann : ∀ z, f z = c → ∀ ℓ : F →L[ℝ] ℝ,
      (∀ x, ℓ ((fderiv ℝ f z) (x, 0)) = 0) →
      (∀ p, ℓ ((fderiv ℝ f z) (0, p)) = 0) → ℓ = 0)
    (hk : (i.toNat + 1 : ℕ) ≤ k) :
    ∀ᶠ p in residual P, IsRegularParameter f c p ∧
      (∃ charts : ChartedSpace (Fin i.toNat → ℝ) {x // f (x, p) = c}, letI := charts
        IsManifold (𝓘(ℝ, Fin i.toNat → ℝ)) k {x // f (x, p) = c} ∧
        ContMDiff (𝓘(ℝ, Fin i.toNat → ℝ)) (𝓘(ℝ, E)) k
          (Subtype.val : {x // f (x, p) = c} → E)) ∧
      (i < 0 → IsEmpty {x // f (x, p) = c}) := by
  have hk₁ : (1 : ℕ∞ω) ≤ k := by
    calc
      (1 : ℕ∞ω) ≤ ((i.toNat + 1 : ℕ) : ℕ∞ω) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le i.toNat)
      _ ≤ k := hk
  have hreg := residual_regular_of_annihilator (U := univ)
    (fun _ _ _ ↦ hf.contDiffAt) (fun z _ hz ↦ (hFred z hz).1)
    (fun z _ hz ↦ hann z hz) (fun z _ hz ↦ by simpa [(hFred z hz).2] using hk)
  filter_upwards [hreg] with p hp
  have hp' : IsRegularParameter f c p := isRegularParameterOn_univ.1 hp
  exact ⟨hp', JainFirst.regularParameter_levelSet hk₁ hf hp' (fun x hx ↦ hFred (x, p) hx)⟩

/-- Compact index-zero fibres are finite for residual regular parameters, with total
surjectivity derived from annihilator detection. -/
theorem residual_finite_indexZero_of_annihilator [SecondCountableTopology (E × P)]
    {f : E × P → F} {c : F} {k : ℕ∞ω} (hk : 1 ≤ k) (hf : ContDiff ℝ k f)
    (hFred : ∀ z, f z = c →
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E P)).IsFredholm ∧
      ((fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ E P)).index = 0)
    (hann : ∀ z, f z = c → ∀ ℓ : F →L[ℝ] ℝ,
      (∀ x, ℓ ((fderiv ℝ f z) (x, 0)) = 0) →
      (∀ p, ℓ ((fderiv ℝ f z) (0, p)) = 0) → ℓ = 0)
    (hcompact : ∀ p, IsCompact {x : E | f (x, p) = c}) :
    ∀ᶠ p in residual P, IsRegularParameter f c p ∧ Finite {x : E // f (x, p) = c} := by
  apply JainFirst.residual_finite_regular_indexZero hk hf hFred _ hcompact
  intro z hz
  have hs := surjective_coprod_of_annihilator
    (B := (fderiv ℝ f z).comp (ContinuousLinearMap.inr ℝ E P))
    (hFred z hz).1 (hann z hz)
  rwa [ContinuousLinearMap.coprod_comp_inl_inr] at hs

end JainFirst.UREG
