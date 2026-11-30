module

public import JainFirst.Floer.V5.Native.PolygonHamiltonianSeedParameters
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyCoherentData
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyAction
public import JainFirst.Floer.V5.Native.PolygonSeedSelectedSingleton
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters

/-! The selected summable parameter drives one actual coherent polygon family
on the common harmonic atlas and preserves its fixed pair data. -/

open Complex Function Set TauCeti
open scoped ContDiff ENNReal Manifold TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

public noncomputable section

namespace JainFirst.Floer.V5.Native

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  {σ : SmoothTwoForm I M} {L : O → Set M}

local notation "A" => HamiltonianSeedParameters
local notation "F" => (ℂ →L[ℝ] ℝ)
local notation "Iₛ" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) I)
local notation "Field" k => C^k⟮Iₛ, OnePoint ℂ × M; 𝓘(ℝ,F), F⟯

set_option maxHeartbeats 2700000 in
/-- The very same chosen family has actual fixed pairs, coherent geometry, joint
smooth coefficients, and the positive exact own-arity singleton derivatives. -/
theorem exists_coherentPolygonHamiltonianSeedParameters
    (pair : O → O → StripData σ) (J : SmoothAlmostComplexStructure I M) (hJ : σ.Compatible J)
    (degree : ∀ a b, HamiltonianChord (pair a b) (L a) (L b) → ZMod 2)
    (h₀ : ∀ a b x, (pair a b).complexStructure.tangentEndomorphism (0,x) = J.toEndomorphism x)
    (h₁ : ∀ a b x, (pair a b).complexStructure.tangentEndomorphism (1,x) = J.toEndomorphism x) :
    ∃ (f : ℕ → Field ∞) (w : ℕ → ℝ) (κ : ℕ → ℂ → M → A →L[ℝ] F)
      (hκ : ∀ r, ContMDiff Iₛ 𝓘(ℝ,A →L[ℝ] F) ∞ (fun q : ℂ × M ↦ κ r q.1 q.2)),
      let η (r : ℕ) (a : A) (z : ℂ) (x : M) := κ r z x a
      let hη := blockSeedParameterCoefficients_smooth_of_CLM κ hκ
      let D := blockSeedParameterGeometry η hη (blockFloerGeometry pair J hJ degree)
      (∀ j, 0 < w j) ∧
      (∀ g : Field ∞, hamiltonianSeedToC1 g ∈ closure (range (hamiltonianSeedToC1 ∘ f))) ∧
      (∀ r s j ζ x, κ r ζ x (lp.single (1 : ℝ≥0∞) (Nat.pair s j) 1) =
        if s = r then w (Nat.pair s j) • f j ((ζ : OnePoint ℂ),x) else 0) ∧
      (∀ a, (D a).pairData = pair ∧ Coherent (D a) (affineNormalizedCenteredAtlas O)
        (affineNormalizedCenteredCornerTransition O) (fun _ ↦ J)) ∧
      (∀ n X (d : PolygonDomain n),
        ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod (𝓘(ℝ,ℂ).prod I))) 𝓘(ℝ) ∞
          (fun q : A × ℂ × ℂ × M ↦ NativeInterface.oneForm
            ((D q.1).polygonData n X d) q.2.1 q.2.2.1 q.2.2.2)
          (univ ×ˢ d.surface ×ˢ univ ×ˢ univ)) ∧
      (∀ n X (d : PolygonDomain n) (x₀ : M),
        ContDiffOn ℝ ∞ (fun q : A × ℂ × E ↦ inTangentCoordinates I I id id
          (((D q.1).polygonData n X d).complexStructure q.2.1).toEndomorphism
            x₀ ((extChartAt I x₀).symm q.2.2))
          (univ ×ˢ d.surface ×ˢ (extChartAt I x₀).target)) ∧
      (∀ n X (d : PolygonDomain n) z x v a,
        HasFDerivAt (fun q : A ↦ ((D q).polygonData n X d).hamiltonianForm z x v)
          (blockSeedFamilyParameterCLM κ d z x v) a) ∧
      (∀ n, 2 ≤ n → ∀ (d : PolygonDomain n) j z x v,
        blockSeedFamilyParameterCLM κ d z x v (lp.single (1 : ℝ≥0∞) (Nat.pair n j) 1) =
          w (Nat.pair n j) * blockSeedHamiltonian n (fun ζ y ↦ f j ((ζ : OnePoint ℂ),y)) d z x v) := by
  obtain ⟨f,w,C,hw,hC,_,hDense,hRead⟩ := exists_polygonHamiltonianSeedParameters (I := I) (M := M)
  let κ (r : ℕ) (z : ℂ) (x : M) := C r (z,x)
  let hκ (r : ℕ) : ContMDiff Iₛ 𝓘(ℝ,A →L[ℝ] F) ∞ (fun q : ℂ × M ↦ κ r q.1 q.2) := hC r
  let η (r : ℕ) (a : A) (z : ℂ) (x : M) := κ r z x a
  let hη := blockSeedParameterCoefficients_smooth_of_CLM κ hκ
  let base := blockFloerGeometry pair J hJ degree
  refine ⟨f,w,κ,hκ,hw,hDense,hRead,?_,?_,?_,?_,?_⟩
  · intro a
    refine ⟨?_,blockSeedParameterGeometry_realizedCoherent pair J hJ degree h₀ h₁ η hη a⟩
    change (blockSeedParameterGeometry η hη base a).pairData = pair
    rw [blockSeedParameterGeometry,blockSeedFamilyFloerGeometry_pairData]
    exact blockFloerGeometry_pairData pair J hJ degree
  · exact fun _ X d ↦ blockSeedParameterGeometry_oneForm_smooth η hη base X d
  · exact fun _ X d x₀ ↦ blockSeedParameterGeometry_structure_smooth η hη base X d x₀
  · exact fun _ X d z x v a ↦ blockSeedParameterGeometry_form_hasFDerivAt κ hη base X d z x v a
  · exact fun n hn d j z x v ↦
      blockSeedFamilyParameterCLM_apply_selectedSingleton κ (fun i ↦ f i) w hRead hn d j z x v

end JainFirst.Floer.V5.Native

