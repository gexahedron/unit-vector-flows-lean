module

public import JainFirst.SmithFilteredComparison
public import JainFirst.EquatorCompletion
public import TauCeti.RingTheory.AdicCompletion.Finite
public import TauCeti.RingTheory.Ideal.Operations
public import TauCeti.RingTheory.MvPowerSeries.Ideal

/-!
# Completeness of the coefficient and length filtrations

This supplies the algebraic completeness inputs in Smith's Lemmas 4.2 and 4.3. Finite
modules over a complete Noetherian ring are complete. Products of complete filtrations are
complete; finite generation of the powers of the ideal identifies the coordinate filtration
on an arbitrary product with its actual ideal-power filtration. The latter matters for
Hochschild cochains, which form a product over all lengths, rather than a direct sum.

The complete filtered comparison itself is in `SmithFilteredComparison`. Flat base change
for the two parities is already `JainFirst.periodicCohomologyBaseChangeIso`.
-/

@[expose] public noncomputable section

namespace JainFirst.SmithComparison

variable {R : Type*} [CommRing R] {ι : Type*} {E : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]

/-- The coordinate filtration on an arbitrary product. -/
def piFiltration (F : ∀ i, ℕ → Submodule R (E i)) (n : ℕ) :
    Submodule R (∀ i, E i) := Submodule.pi Set.univ (fun i ↦ F i n)

/-- Membership in the product filtration is coordinatewise. -/
@[simp] theorem mem_piFiltration (F : ∀ i, ℕ → Submodule R (E i))
    (n : ℕ) (x : ∀ i, E i) : x ∈ piFiltration F n ↔ ∀ i, x i ∈ F i n := by
  simp [piFiltration, Submodule.mem_pi]

/-- Arbitrary products of complete separated filtrations are complete and separated. -/
theorem completeFiltration_pi (F : ∀ i, ℕ → Submodule R (E i))
    (hF : ∀ i, TauCeti.IsCompleteFiltration (F i)) :
    TauCeti.IsCompleteFiltration (piFiltration F) where
  antitone _ _ h x hx := (mem_piFiltration _ _ _).mpr fun i ↦
    (hF i).antitone h ((mem_piFiltration _ _ _).mp hx i)
  eq_zero_of_forall_mem x hx := funext fun i ↦
    (hF i).eq_zero_of_forall_mem (x i) fun n ↦ (mem_piFiltration _ _ _).mp (hx n) i
  exists_limit x hx := by
    choose L hL using fun i ↦ (hF i).exists_limit (fun n ↦ x n i) fun n ↦
      (mem_piFiltration _ _ _).mp (hx n) i
    exact ⟨L, fun n ↦ (mem_piFiltration _ _ _).mpr fun i ↦ hL i n⟩

/-- Finite generation is exactly what permits an ideal to act coordinatewise on an
arbitrary product. No finiteness of the product index is required. -/
theorem ideal_smul_top_pi (I : Ideal R) (hI : I.FG) :
    I • (⊤ : Submodule R (∀ i, E i)) =
      Submodule.pi Set.univ (fun i ↦ I • (⊤ : Submodule R (E i))) := by
  classical
  apply le_antisymm
  · apply Submodule.smul_le.mpr
    intro r hr x _
    rw [Submodule.mem_pi]
    exact fun i _ ↦ Submodule.smul_mem_smul hr Submodule.mem_top
  · intro x hx
    obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
    have hs' : Ideal.span (Set.range s) = I := hs
    have hxi (i : ι) : ∃ m : Fin n → E i, ∑ j, s j • m j = x i := by
      apply Submodule.mem_span_range_smul_top_iff_exists_fun.mp
      rw [hs']
      exact (Submodule.mem_pi.mp hx) i (Set.mem_univ i)
    choose m hm using hxi
    rw [← hs']
    apply Submodule.mem_span_range_smul_top_iff_exists_fun.mpr
    refine ⟨fun j i ↦ m i j, funext fun i ↦ ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply] using hm i

/-- Over a Noetherian ring, the actual ideal-power filtration on an arbitrary product
of adically complete modules is complete. This handles the infinite length product in
the completed Hochschild cochain module. -/
theorem completeFiltration_adic_pi [IsNoetherianRing R] (I : Ideal R)
    [∀ i, IsAdicComplete I (E i)] :
    TauCeti.IsCompleteFiltration (adicFiltration I (∀ i, E i)) := by
  have h : adicFiltration I (∀ i, E i) =
      piFiltration (fun i ↦ adicFiltration I (E i)) := by
    funext n
    exact ideal_smul_top_pi (I ^ n) (IsNoetherian.noetherian _)
  rw [h]
  exact completeFiltration_pi _ fun _ ↦ completeFiltration_adic I

/-- The infinite-product completeness result in Mathlib's adic API, ready for the
coefficient-ring version of the completed Smith square. -/
theorem adicComplete_pi [IsNoetherianRing R] (I : Ideal R)
    [∀ i, IsAdicComplete I (E i)] : IsAdicComplete I (∀ i, E i) :=
  adicComplete_of_completeFiltration I (completeFiltration_adic_pi I)

/-- Finite modules over an adically complete Noetherian coefficient ring have the
complete filtration required for Smith's comparison. Freeness is unnecessary here. -/
theorem completeFiltration_adic_finite [IsNoetherianRing R] (I : Ideal R)
    [IsAdicComplete I R] (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    TauCeti.IsCompleteFiltration (adicFiltration I M) := by
  let : IsAdicComplete I M := IsAdicComplete.of_finite I M
  exact completeFiltration_adic I

/-- The length filtration of a product of cochain modules. -/
def lengthFiltration {C : ℕ → Type*} [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]
    (p : ℕ) : Submodule R (∀ n, C n) where
  carrier := {x | ∀ n, n < p → x n = 0}
  zero_mem' := by simp
  add_mem' hx hy n hn := by rw [Pi.add_apply, hx n hn, hy n hn, add_zero]
  smul_mem' r x hx n hn := by rw [Pi.smul_apply, hx n hn, smul_zero]

/-- Length zero is the whole completed cochain module, so the filtration is exhaustive. -/
theorem lengthFiltration_zero {C : ℕ → Type*} [∀ n, AddCommGroup (C n)]
    [∀ n, Module R (C n)] : lengthFiltration (R := R) (C := C) 0 = ⊤ := by
  ext x
  simp [lengthFiltration]

/-- The length filtration of the full product of cochains is complete and separated. -/
theorem completeFiltration_length {C : ℕ → Type*} [∀ n, AddCommGroup (C n)]
    [∀ n, Module R (C n)] :
    TauCeti.IsCompleteFiltration (lengthFiltration (R := R) (C := C)) :=
  TauCeti.isCompleteFiltration_pi id _ fun _ _ ↦ Iff.rfl

section PowerSeries

variable {K σ : Type*} [Field K] [Finite σ]

/-- The maximal-ideal filtration of a finite module over `K[[t₁,…,t_N]]` is complete.
This applies in characteristic two and imposes no condition on a Jacobian quotient. -/
theorem completeFiltration_powerSeries (M : Type*) [AddCommGroup M]
    [Module (MvPowerSeries σ K) M] [Module.Finite (MvPowerSeries σ K) M] :
    TauCeti.IsCompleteFiltration
      (adicFiltration (IsLocalRing.maximalIdeal (MvPowerSeries σ K)) M) := by
  have hI : IsLocalRing.maximalIdeal (MvPowerSeries σ K) =
      Ideal.span (Set.range MvPowerSeries.X) := MvPowerSeries.maximalIdeal_eq_span_range_X
  rw [hI]
  exact completeFiltration_adic_finite _ M

end PowerSeries

end JainFirst.SmithComparison
