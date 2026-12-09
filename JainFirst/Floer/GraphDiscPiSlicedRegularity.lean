module

public import JainFirst.Floer.GraphDiscSliceNormalization
public import JainFirst.Floer.GraphDiscPiRegularity
public import JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.GraphDiscSliceNormalization
import all JainFirst.Floer.GraphDiscPiRegularity
import all JainFirst.Floer.RoundDiscProductLinearization

/-!
# The actual marked-source normalization of a whole graph disc

A finite product inherits the two source vectors only from its selected
active factor. The other factors receive zero vectors. All coordinate
changes act on the literal completed raw source and Lp target, so the
result applies to the derivative of the same original graph residual.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ENNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

section FiniteFactors

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]

/-- The selected active factor supplies both source directions in the
literal finite direct sum. All inactive coordinates are exactly zero. -/
def graphDiscPiMapNormalization (a : ι) (A : ∀ i, X i →L[ℝ] Y i)
    (N : GraphDiscSliceNormalization (A a)) :
    GraphDiscSliceNormalization (ContinuousLinearMap.piMap A) where
  slice := N.slice.comp (ContinuousLinearMap.proj a)
  orbit₀ := Pi.single a N.orbit₀
  orbit₁ := Pi.single a N.orbit₁
  kernel₀ := by
    ext i
    change (A i) (Pi.single a N.orbit₀ i) = 0
    by_cases h : i = a
    · subst i
      simpa only [Pi.single_eq_same] using N.kernel₀
    · simp [Pi.single_eq_of_ne h]
  kernel₁ := by
    ext i
    change (A i) (Pi.single a N.orbit₁ i) = 0
    by_cases h : i = a
    · subst i
      simpa only [Pi.single_eq_same] using N.kernel₁
    · simp [Pi.single_eq_of_ne h]
  slice₀ := by simpa using N.slice₀
  slice₁ := by simpa using N.slice₁

end FiniteFactors

section NativePi

variable {ι E : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- The actual original native product operator carries the active
factor's two source vectors through the full raw-jet coordinate map. -/
def graphDiscPiNormalization (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (A : ∀ i, W(P i) →L[ℝ] Lp E p μ)
    (N : GraphDiscSliceNormalization (A a)) :
    GraphDiscSliceNormalization (graphDiscPiDerivative P A) :=
  (graphDiscPiMapNormalization a A N).conjugate
    (graphDiscPiDomainEquiv P) (graphDiscPiLpEquiv (ι := ι) (E := E) (p := p) μ).symm

/-- The original normalization reads only the original active completed
factor and imposes no extra source constraint elsewhere. -/
theorem graphDiscPiNormalization_slice (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (A : ∀ i, W(P i) →L[ℝ] Lp E p μ)
    (N : GraphDiscSliceNormalization (A a)) (x : W(graphDiscPiPlanes P)) :
    (graphDiscPiNormalization P a A N).slice x =
      N.slice (graphDiscPiDomainEquiv P x a) := rfl

variable [CompleteSpace E]

/-- Both original native operators are now related by their actual
source normalization: full index is additive; sliced index is smaller
by exactly two and the sliced derivative remains onto. -/
theorem graphDiscPiDerivative_normalized_regular
    (P : ι → ℂ → Submodule ℝ E) (a : ι)
    (A : ∀ i, W(P i) →L[ℝ] Lp E p μ)
    (N : GraphDiscSliceNormalization (A a))
    (hF : ∀ i, (A i).IsFredholm) (hS : ∀ i, Surjective (A i)) :
    let n := graphDiscPiNormalization P a A N
    let D := (graphDiscPiDerivative P A).comp n.slice.ker.subtypeL
    ContinuousLinearMap.IsFredholm (𝕜 := ℝ) (E := n.slice.ker)
      (F := Lp (ι → E) p μ) D ∧
    ContinuousLinearMap.index (𝕜 := ℝ) (E := n.slice.ker)
      (F := Lp (ι → E) p μ) D = (∑ i, (A i).index) - 2 ∧
    Surjective D := by
  obtain ⟨hF', hI, hS'⟩ := graphDiscPiDerivative_regular P A hF hS
  obtain ⟨hsF, hsI, hsS⟩ := (graphDiscPiNormalization P a A N).sliced_regular hF' hS'
  exact ⟨hsF, hsI.trans (congrArg (fun z : ℤ ↦ z - 2) hI), hsS⟩

end NativePi

section Binary

variable {X Y E F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A left active factor normalizes a binary product without a second
slice on the constant factor. -/
def graphDiscProdMapNormalization (A : X →L[ℝ] E) (B : Y →L[ℝ] F)
    (N : GraphDiscSliceNormalization A) : GraphDiscSliceNormalization (A.prodMap B) where
  slice := N.slice.comp (ContinuousLinearMap.fst ℝ X Y)
  orbit₀ := (N.orbit₀, 0)
  orbit₁ := (N.orbit₁, 0)
  kernel₀ := by
    change (A N.orbit₀, B 0) = (0, 0)
    rw [N.kernel₀, map_zero]
  kernel₁ := by
    change (A N.orbit₁, B 0) = (0, 0)
    rw [N.kernel₁, map_zero]
  slice₀ := N.slice₀
  slice₁ := N.slice₁

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- The binary constructor uses the actual original native product
source and target equivalences, not an abstract replacement space. -/
def graphDiscProductNormalization (P : ℂ → Submodule ℝ E)
    (Q : ℂ → Submodule ℝ F)
    (A : W(P) →L[ℝ] Lp E p μ) (B : W(Q) →L[ℝ] Lp F p μ)
    (N : GraphDiscSliceNormalization A) :
    GraphDiscSliceNormalization (roundDiscProductDerivative A B) :=
  (graphDiscProdMapNormalization A B N).conjugate
    (roundDiscProductDomainEquiv P Q) (roundDiscProductLpEquiv (E := E) (F := F) (p := p) μ).symm

end Binary

end JainFirst.NativeInterface.V2
