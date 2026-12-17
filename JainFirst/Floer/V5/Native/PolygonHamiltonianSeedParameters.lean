module

public import JainFirst.Floer.V5.Native.DenseCompactHamiltonianSeeds
public import JainFirst.Floer.CompactifiedHamiltonianSeeds

/-! A single separable Banach parameter supplies jointly smooth covectors on
the actual normalized source of every polygon arity. -/

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

public noncomputable section

namespace JainFirst.Floer.V5.Native

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

local notation "P" => HamiltonianSeedParameters
local notation "F" => (ℂ →L[ℝ] ℝ)
local notation "Iₛ" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) I)
local notation "Field" k => C^k⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯

set_option maxHeartbeats 1900000 in
/-- The jointly smooth operator-norm covector assignment is shared by all
arities. One positive singleton selects one seed at one arity. -/
theorem exists_polygonHamiltonianSeedParameters :
    ∃ (f : ℕ → Field ∞) (w : ℕ → ℝ) (κ : ℕ → (ℂ × M) → P →L[ℝ] F),
      (∀ j, 0 < w j) ∧
      (∀ r, ContMDiff Iₛ 𝓘(ℝ,P →L[ℝ] F) ∞ (κ r)) ∧
      (∀ r, ContMDiff (𝓘(ℝ,P).prod Iₛ) 𝓘(ℝ,F) ∞ (fun q : P × (ℂ × M) ↦ κ r q.2 q.1)) ∧
      (∀ g : Field ∞, hamiltonianSeedToC1 g ∈ closure (range (hamiltonianSeedToC1 ∘ f))) ∧
      ∀ r s j ζ x, κ r (ζ,x) (lp.single (1 : ℝ≥0∞) (Nat.pair s j) 1) =
        if s = r then w (Nat.pair s j) • f j ((ζ : OnePoint ℂ),x) else 0 := by
  let : LocallyCompactSpace (ModelProd ℂ H) := ModelWithCorners.locallyCompactSpace Iₛ
  let : FiniteDimensional ℝ F := ContinuousLinearMap.finiteDimensional
  obtain ⟨f,w,A,hw,hA,hDense,hRead⟩ :=
    exists_denseCompactHamiltonianSeedFamily (I := Iₛ) (M := OnePoint ℂ × M) («F» := F)
  let a (p : ℂ × M) : OnePoint ℂ × M := ((p.1 : OnePoint ℂ),p.2)
  let κ (r : ℕ) := A r ∘ a
  have ha : ContMDiff Iₛ Iₛ ∞ a :=
    (contMDiff_onePoint_complex_coe.comp contMDiff_fst).prodMk contMDiff_snd
  have hκ (r : ℕ) : ContMDiff Iₛ 𝓘(ℝ,P →L[ℝ] F) ∞ (κ r) := (hA r).comp ha
  exact ⟨f,w,κ,hw,hκ,fun r ↦ ((hκ r).comp contMDiff_snd).clm_apply contMDiff_fst,
    hDense,fun r s j ζ x ↦ hRead r s j ((ζ : OnePoint ℂ),x)⟩

end JainFirst.Floer.V5.Native

