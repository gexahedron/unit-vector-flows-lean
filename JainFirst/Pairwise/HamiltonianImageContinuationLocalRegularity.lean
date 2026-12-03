module

public import JainFirst.Pairwise.HamiltonianImageContinuationFiniteFamily
public import TauCeti.Analysis.Fredholm.SmallPerturbation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local rigid solutions from literal finite continuation parameters

A realized index-zero state chart can be regularized locally by the
actual finite Hamiltonian parameters. The total derivative at the
chosen strip is derived from its native parameter restriction; nearby
regular parameters give genuinely isolated zeros of the realized chart.
No global Sobolev atlas, compactness of the full moduli space, or finite
continuation count is assumed or asserted.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

section Local

variable {X P Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Around a realized index-zero zero with onto total derivative, all
nearby fixed-parameter zeros are isolated outside a single nowhere
dense set of parameters. This is purely local: no finite-carrier
hypothesis is hidden in the definition of the zero set. -/
theorem exists_open_indexZero_isolated_regularParameters
    {f : X × P → Y} {c : Y} {y₀ : X × P} {W : Set (X × P)}
    (hW : IsOpen W) (hyW : y₀ ∈ W) (hf : ContDiffOn ℝ 1 f W) (hzero : f y₀ = c)
    (hFred : ((fderiv ℝ f y₀).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm)
    (hidx : ((fderiv ℝ f y₀).comp (ContinuousLinearMap.inl ℝ X P)).index = 0)
    (htotal : Surjective (fderiv ℝ f y₀)) :
    ∃ U : Set (X × P), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ W ∧
      ∃ B : Set P, IsNowhereDense B ∧ ∀ p ∉ B, ∀ x, (x, p) ∈ U → f (x, p) = c →
        ((fderiv ℝ f (x, p)).comp (ContinuousLinearMap.inl ℝ X P)).IsInvertible ∧
        ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, f (y, p) = c → y = x := by
  let z₀ : {z : X × P | f z = c} := ⟨y₀, hzero⟩
  have hfa := hf.contDiffAt (hW.mem_nhds hyW)
  obtain ⟨Q, hQ, B, hB, hbad⟩ :=
    exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl z₀ hfa hFred htotal
      (by change (((fderiv ℝ f y₀).comp (ContinuousLinearMap.inl ℝ X P)).index.toNat + 1 : ℕ) ≤
          (1 : ℕ∞ω)
          rw [hidx]
          simp)
  obtain ⟨Q₀, hQ₀, hQ₀Q⟩ := (mem_nhds_subtype _ z₀ Q).1 hQ
  let A (q : X × P) := (fderiv ℝ f q).comp (ContinuousLinearMap.inl ℝ X P)
  have hc : ContinuousAt A y₀ :=
    ((hf.continuousOn_fderiv_of_isOpen hW le_rfl).continuousAt
      (hW.mem_nhds hyW)).clm_comp continuousAt_const
  have hA := hc.eventually hFred.eventually_isFredholm_and_index_eq
  have hnear : ∀ᶠ q in 𝓝 y₀, q ∈ Q₀ ∧ q ∈ W ∧ (A q).IsFredholm ∧ (A q).index = 0 := by
    filter_upwards [hQ₀, hW.mem_nhds hyW, hA] with q hqQ hqW hq
    exact ⟨hqQ, hqW, hq.1, hq.2.trans hidx⟩
  obtain ⟨U, hU, hUo, hU₀⟩ := eventually_nhds_iff.1 hnear
  refine ⟨U, hUo, hU₀, fun q hq ↦ (hU q hq).2.1, B, hB, fun p hp x hx hx₀ ↦ ?_⟩
  have hs : Surjective (A (x, p)) := by
    by_contra hn
    exact hp (hbad ⟨(x, p), hx₀⟩ (hQ₀Q (hU _ hx).1) hn)
  have hfstate := (hU (x, p) hx).2.2.1
  let : FiniteDimensional ℝ (A (x, p)).ker := hfstate.finite_ker
  have hind := (hU (x, p) hx).2.2.2
  have hfin : Module.finrank ℝ (A (x, p)).ker = 0 := by
    have hh := (ContinuousLinearMap.index_of_surjective (A (x, p)) hs).symm.trans hind
    exact_mod_cast hh
  have hker : (A (x, p)).ker = ⊥ := Submodule.finrank_eq_zero.1 hfin
  have hinj : Injective (A (x, p)) := LinearMap.ker_eq_bot.1 hker
  have hbij : Bijective (A (x, p)) := ⟨hinj, hs⟩
  refine ⟨ContinuousLinearMap.isInvertible_iff_isFredholm_and_bijective.2 ⟨hfstate, hbij⟩, ?_⟩
  let e : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective (A (x, p)) hker (LinearMap.range_eq_top.2 hs)
  let g (t : X) := f (t, p)
  have hgf : ContDiffAt ℝ 1 g x :=
    (hf.contDiffAt (hW.mem_nhds (hU _ hx).2.1)).comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hgd : HasFDerivAt g (e : X →L[ℝ] Y) x := by
    change HasFDerivAt (fun t ↦ f (t, p)) (A (x, p)) x
    exact ((hf.contDiffAt (hW.mem_nhds (hU _ hx).2.1)).differentiableAt
      one_ne_zero).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x p)
  let Φ := hgf.toOpenPartialHomeomorph g hgd one_ne_zero
  have hxΦ : x ∈ Φ.source := hgf.mem_toOpenPartialHomeomorph_source hgd one_ne_zero
  have hcΦ : (Φ : X → Y) = g := hgf.toOpenPartialHomeomorph_coe hgd one_ne_zero
  refine ⟨Φ.source, Φ.open_source, hxΦ, fun y hy hfy ↦ Φ.injOn hy hxΦ ?_⟩
  rw [hcΦ]
  exact hfy.trans hx₀.symm

end Local

local notation "ρ" => Complex.equivRealProdCLM

variable {E H M V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ E] [T2Space M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {Ω : Opens ℂ} {W : Set ℂ} {p q : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]

local notation "Y" => Lp V p (Measure.restrict (volume : Measure ℂ) (Ω : Set ℂ))

/-- The locally regular family can be chosen from the finite actual smooth
Hamiltonians, not from arbitrary target vectors. The remaining realization
premise is a C¹ state chart with its exact state derivative and exact
native Hamiltonian restriction at the reference strip. Its parameter
derivative and the local generic isolation are proved. -/
theorem exists_locally_rigid_continuationFiniteHamiltonianFamily
    {D : ContinuationData form} {lower upper : ChordInterval → Set M}
    {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper input output)
    (frame : ∀ z : ℂ, TangentSpace I (stripMap u.map (ρ z)) ≃L[ℝ] V)
    (hframe : ∀ v : (z : ℂ) → TangentSpace I (stripMap u.map (ρ z)),
      ContinuousOn (fun z ↦ (⟨stripMap u.map (ρ z), v z⟩ : TangentBundle I M)) Ω →
      ContinuousOn (fun z ↦ frame z (v z)) Ω)
    (hω : form.IsNondegenerate) (L : X →L[ℝ] Y) (hL : L.IsFredholm) (hLidx : L.index = 0)
    {Jcr Scr : ℂ → V →L[ℝ] V} (hΩ : IsPreconnected (Ω : Set ℂ))
    (hJcr : ContDiffOn ℝ 3 Jcr Ω) (hScr : ContDiffOn ℝ 2 Scr Ω)
    (hJsq : ∀ z ∈ Ω, Jcr z * Jcr z = -1)
    {κ : ℂ → ℝ} (hκ : ContinuousOn κ Ω) (hκne : ∀ z ∈ Ω, κ z ≠ 0)
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (htest : ∀ φ : 𝓓(Ω, V), ∃ x : X, L x =ᵐ[volume.restrict Ω] fun z ↦ κ z •
      (fderiv ℝ (φ : ℂ → V) z 1 + Jcr z (fderiv ℝ (φ : ℂ → V) z Complex.I) + Scr z (φ z)))
    (hW : IsOpen W) (hWne : W.Nonempty) (hWΩ : W ⊆ Ω)
    (hchart : ∀ (m : ℕ) (K : Fin m → ContinuationHamiltonianOver I M W),
      ∃ (f : X × (Fin m → ℝ) → Y) (U : Set (X × (Fin m → ℝ))),
        IsOpen U ∧ (0, 0) ∈ U ∧ ContDiffOn ℝ 1 f U ∧ f (0, 0) = 0 ∧
        (fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inl ℝ X (Fin m → ℝ)) = L ∧
        ∀ᶠ a : Fin m → ℝ in 𝓝 0, f (0, a) =
          continuationWeightedHamiltonianColumn u frame hframe hκ hω hWΩ
            (finiteHamiltonianCombination K a)) :
    ∃ (m : ℕ) (K : Fin m → ContinuationHamiltonianOver I M W) (f : X × (Fin m → ℝ) → Y),
      (∀ᶠ a : Fin m → ℝ in 𝓝 0, f (0, a) =
        continuationWeightedHamiltonianColumn u frame hframe hκ hω hWΩ
          (finiteHamiltonianCombination K a)) ∧
      ∃ U : Set (X × (Fin m → ℝ)), IsOpen U ∧ (0, 0) ∈ U ∧ ContDiffOn ℝ 1 f U ∧
      ∃ B : Set (Fin m → ℝ), IsNowhereDense B ∧
        ∀ p ∉ B, ∀ x, (x, p) ∈ U → f (x, p) = 0 →
          ((fderiv ℝ f (x, p)).comp (ContinuousLinearMap.inl ℝ X (Fin m → ℝ))).IsInvertible ∧
          ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∀ y ∈ N, f (y, p) = 0 → y = x := by
  obtain ⟨m, K, hOnto⟩ := exists_surjective_continuationFiniteHamiltonianFamily
    u frame hframe hκ hω hWΩ L hL hΩ hJcr hScr hJsq hκne hp hpt hq hqt htest hW hWne
  obtain ⟨f, U, hUo, hU₀, hUf, hf0, hA, hfK⟩ := hchart m K
  let B := continuationWeightedHamiltonianParameterMap (p := p) u frame hframe hκ hω hWΩ K
  have hD₀ : HasFDerivAt f (fderiv ℝ f (0, 0)) (0, 0) :=
    ((hUf.contDiffAt (hUo.mem_nhds hU₀)).differentiableAt one_ne_zero).hasFDerivAt
  have hDparam : HasFDerivAt (fun a : Fin m → ℝ ↦ f (0, a))
      ((fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inr ℝ X (Fin m → ℝ))) 0 :=
    hD₀.comp 0 (hasFDerivAt_prodMk_right 0 0)
  have hB : (fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inr ℝ X (Fin m → ℝ)) = B :=
    hDparam.unique ((hasFDerivAt_continuationWeightedHamiltonianColumn_finiteHamiltonianCombination
      u frame hframe hκ hω hWΩ K 0).congr_of_eventuallyEq hfK)
  have htotal : Surjective (fderiv ℝ f (0, 0)) := by
    rw [← ContinuousLinearMap.coprod_comp_inl_inr (fderiv ℝ f (0, 0)), hA, hB]
    exact hOnto
  obtain ⟨S, hSo, hS₀, hSU, B₀, hB₀, hIso⟩ := exists_open_indexZero_isolated_regularParameters
    hUo hU₀ hUf hf0 (by rw [hA]; exact hL) (by rwa [hA]) htotal
  exact ⟨m, K, f, hfK, S, hSo, hS₀, hUf.mono hSU, B₀, hB₀, hIso⟩

end JainFirst.Floer
