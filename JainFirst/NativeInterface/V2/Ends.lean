module

public import JainFirst.NativeInterface.Ends
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Basic

/-!
# V2: smooth flows and geometric endpoint planes

V1 declaration map: `HamiltonianFlow` and `NondegeneratePair` are superseded by the
same names in this namespace; `nondegeneratePair_zero` is replaced below.
`ExponentialChordAsymptotics` is unchanged, re-exported. `ChordDecayAcceptance` is
superseded in `V2.Sobolev`. The defective V1 flow predicate is deliberately not used.
The derivative equation alone is insufficient because `mfderiv` has a junk value.

The flow is jointly smooth on a neighbourhood of the closed time interval (here an
extension to all real times). Uniqueness is asserted only on that interval. Endpoint
planes are derivative ranges of the supplied Lagrangian embeddings, never free fields.
-/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : PairData (form := form))

/-- A jointly smooth family with the initial value and actual Hamiltonian ODE. -/
def HamiltonianFlow (φ : ℝ → M → M) : Prop :=
  ContMDiff ((𝓘(ℝ)).prod I) I ∞ (fun p : ℝ × M ↦ φ p.1 p.2) ∧
    (∀ x, φ 0 x = x) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      mfderiv 𝓘(ℝ) I (fun r ↦ φ r x) t (1 : ℝ) =
        form.hamiltonianVectorField (fun y ↦ D.hamiltonian (t, y)) (φ t x)

/-- The identity is a genuine smooth flow of the zero Hamiltonian. -/
theorem hamiltonianFlow_zero (hD : ∀ t x, D.hamiltonian (t, x) = 0) :
    HamiltonianFlow D (fun _ x ↦ x) := by
  refine ⟨contMDiff_snd, fun _ ↦ rfl, ?_⟩
  intro t _ x
  rw [mfderiv_const, show (fun y ↦ D.hamiltonian (t, y)) = fun _ ↦ 0 from
    funext (hD t), SmoothTwoForm.hamiltonianVectorField_const]
  rfl

/-- Non-vacuity: every accepted zero-Hamiltonian flow is the identity on `[0,1]`. -/
theorem HamiltonianFlow.eq_id_of_zero {φ : ℝ → M → M}
    (h : HamiltonianFlow D φ) (hD : ∀ t x, D.hamiltonian (t, x) = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : M) : φ t x = x := by
  have hs : ContMDiff 𝓘(ℝ) I ∞ (fun r ↦ φ r x) :=
    h.1.comp (contMDiff_id.prodMk contMDiff_const)
  have hz (s : ℝ) (hs' : s ∈ Ioo (0 : ℝ) 1) :
      mfderiv 𝓘(ℝ) I (fun r ↦ φ r x) s = 0 := by
    have he := h.2.2 s (Ioo_subset_Icc_self hs') x
    rw [show (fun y ↦ D.hamiltonian (s, y)) = fun _ ↦ 0 from funext (hD s),
      SmoothTwoForm.hamiltonianVectorField_const] at he
    exact ContinuousLinearMap.ext_ring he
  have hc : Ioo (0 : ℝ) 1 ⊆ {s | φ s x = φ (1 / 2) x} := by
    intro s hs'
    exact MDifferentiableOn.apply_eq_of_mfderiv_eq_zero
      (hs.mdifferentiable (by simp)).mdifferentiableOn isOpen_Ioo
      (convex_Ioo _ _).isPreconnected hz hs' (by norm_num)
  have hall := (isClosed_eq hs.continuous continuous_const).closure_subset_iff.mpr hc
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hall
  exact (hall ht).trans ((hall (by simp : (0 : ℝ) ∈ Icc 0 1)).symm.trans (h.2.1 x))

/-- Astra's discontinuous collapse is rejected whenever it changes an initial point. -/
theorem collapse_not_hamiltonianFlow (hD : ∀ t x, D.hamiltonian (t, x) = 0)
    (c x : M) (hx : x ≠ c) :
    ¬ HamiltonianFlow D (fun t y ↦ if t = 0 then y else c) := by
  intro h
  have he := h.eq_id_of_zero D hD (by simp : (1 : ℝ) ∈ Icc 0 1) x
  exact hx (by simpa using he.symm)

section Endpoints

variable {E₀ H₀ N₀ E₁ H₁ N₁ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] {I₁ : ModelWithCorners ℝ E₁ H₁}

/-- Transversality uses precisely the transported tangent images of actual embeddings. -/
def NondegeneratePair (hform : form.IsNondegenerate) (j₀ : N₀ → M) (j₁ : N₁ → M)
    (φ : ℝ → M → M) : Prop :=
  hform.IsLagrangianEmbedding I₀ j₀ ∧ hform.IsLagrangianEmbedding I₁ j₁ ∧
    HamiltonianFlow D φ ∧ ∀ a b, φ 1 (j₀ a) = j₁ b →
      IsCompl (((mfderiv I₀ I j₀ a).range).map
        (mfderiv I I (φ 1) (j₀ a)).toLinearMap)
        ((mfderiv I₁ I j₁ b).range.map
          (tangentSpaceCast I (j₁ b) (φ 1 (j₀ a))).toLinearMap)

/-- Zero Hamiltonian and transverse embedded Lagrangians give nondegenerate pair data. -/
theorem nondegeneratePair_zero (hform : form.IsNondegenerate)
    (j₀ : N₀ → M) (j₁ : N₁ → M)
    (h₀ : hform.IsLagrangianEmbedding I₀ j₀) (h₁ : hform.IsLagrangianEmbedding I₁ j₁)
    (hD : ∀ t x, D.hamiltonian (t, x) = 0)
    (hT : ∀ a b, j₀ a = j₁ b → IsCompl (mfderiv I₀ I j₀ a).range
      ((mfderiv I₁ I j₁ b).range.map
        (tangentSpaceCast I (j₁ b) (j₀ a)).toLinearMap)) :
    NondegeneratePair (I₀ := I₀) (I₁ := I₁) D hform j₀ j₁ (fun _ x ↦ x) := by
  refine ⟨h₀, h₁, hamiltonianFlow_zero D hD, ?_⟩
  intro a b hab
  change IsCompl (((mfderiv I₀ I j₀ a).range).map
    (mfderiv I I id (j₀ a)).toLinearMap) _
  rw [mfderiv_id]
  change IsCompl (((mfderiv I₀ I j₀ a).range).map (LinearMap.id)) _
  simpa only [Submodule.map_id] using hT a b hab

end Endpoints

end JainFirst.NativeInterface.V2
