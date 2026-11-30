module

public import JainFirst.StripUniversalRegularity

/-!
# Simultaneous regularity for countably many index-at-most-two equations

State and equation spaces may vary between charts, while the parameter space is common.
An actual derivative identity identifies the state and parameter operators with the two
restrictions used by Sard--Smale. The index bound reduces the smoothness requirement to
`C³`. This is an assembly theorem: constructing the geometric charts and proving its
displayed derivative, Fredholm and annihilator inputs remain application obligations.
-/

public noncomputable section

open Filter Function Set TauCeti Topology

namespace JainFirst.UREG

variable {ι : Type*} [Countable ι] {E F : ι → Type*} {P : Type*}
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)] [∀ j, CompleteSpace (E j)]
  [∀ j, SecondCountableTopology (E j)]
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, CompleteSpace (F j)]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P] [SecondCountableTopology P]

/-- A common dense residual set regularizes a countable collection of actual `C³`
equations with state Fredholm index at most two. The maps `A` and `B` are identified
with the two derivative restrictions by `hD`, rather than assumed to be those restrictions. -/
theorem dense_residual_regular_index_le_two
    (f : ∀ j, E j × P → F j) (U : ∀ j, Set (E j × P)) (c : ∀ j, F j)
    (A : ∀ j, E j × P → E j →L[ℝ] F j) (B : ∀ j, E j × P → P →L[ℝ] F j)
    (hcont : ∀ j z, z ∈ U j → f j z = c j → ContDiffAt ℝ 3 (f j) z)
    (hD : ∀ j z, z ∈ U j → f j z = c j →
      HasFDerivAt (f j) ((A j z).coprod (B j z)) z)
    (hFred : ∀ j z, z ∈ U j → f j z = c j → (A j z).IsFredholm)
    (hindex : ∀ j z, z ∈ U j → f j z = c j → (A j z).index ≤ 2)
    (hann : ∀ j z, z ∈ U j → f j z = c j → ∀ ℓ : F j →L[ℝ] ℝ,
      (∀ x, ℓ (A j z x) = 0) → (∀ p, ℓ (B j z p) = 0) → ℓ = 0) :
    (∀ᶠ p in residual P, ∀ j, IsRegularParameterOn (f j) (U j) (c j) p) ∧
      Dense {p | ∀ j, IsRegularParameterOn (f j) (U j) (c j) p} := by
  have hA : ∀ j z, z ∈ U j → f j z = c j →
      (fderiv ℝ (f j) z).comp (ContinuousLinearMap.inl ℝ (E j) P) = A j z := by
    intro j z hz hc
    rw [(hD j z hz hc).fderiv]
    ext x
    simp
  have hB : ∀ j z, z ∈ U j → f j z = c j →
      (fderiv ℝ (f j) z).comp (ContinuousLinearMap.inr ℝ (E j) P) = B j z := by
    intro j z hz hc
    rw [(hD j z hz hc).fderiv]
    ext p
    simp
  apply JainFirst.dense_residual_forall
  intro j
  apply residual_regular_of_annihilator (k := 3) (hcont j)
  · intro z hz hc
    rw [hA j z hz hc]
    exact hFred j z hz hc
  · intro z hz hc ℓ hx hp
    apply hann j z hz hc ℓ
    · intro x
      simpa only [← hA j z hz hc, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply] using hx x
    · intro p
      simpa only [← hB j z hz hc, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply] using hp p
  · intro z hz hc
    rw [hA j z hz hc]
    have hn : (A j z).index.toNat + 1 ≤ 3 := by
      have := hindex j z hz hc
      omega
    exact_mod_cast hn

end JainFirst.UREG
