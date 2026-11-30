module

public import JainFirst.Floer.ConsecutiveBlockSeedGeometry
public import JainFirst.Floer.ConsecutiveBlockSeedLinear
public import JainFirst.Floer.ConsecutiveBlockSeedSmooth
import all JainFirst.Floer.ConsecutiveBlockSeedGeometry

/-! The actual stable Floer covector differentiates to its arity-isolated direction. -/

public noncomputable section

open Complex TauCeti
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  (η κ : ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 v))
  (hκ : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ κ p.1 p.2 v))

include hη hκ in
theorem blockSeedDirection_smooth (t : ℝ) (v : ℂ) :
    ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ (η p.1 p.2 + t • κ p.1 p.2) v) := by
  have hT : ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun _ : ℂ × M ↦ t) := contMDiff_const
  have he : (fun p : ℂ × M ↦ (η p.1 p.2 + t • κ p.1 p.2) v) =
      (fun p : ℂ × M ↦ η p.1 p.2 v) + (fun _ ↦ t) * (fun p ↦ κ p.1 p.2 v) := by
    funext p
    rw [add_apply,smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply]
  rw [he]
  exact (hη v).add (hT.mul (hκ v))

include hη hκ in
theorem blockSeedDirection_jointSmooth (v : ℂ) :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : ℝ × ℂ × M ↦ (η p.2.1 p.2.2 + p.1 • κ p.2.1 p.2.2) v) := by
  let F := 𝓘(ℝ).prod (𝓘(ℝ,ℂ).prod I)
  let f (p : ℝ × ℂ × M) := η p.2.1 p.2.2 v
  let g (p : ℝ × ℂ × M) := κ p.2.1 p.2.2 v
  have hf : ContMDiff F 𝓘(ℝ) ∞ f := (hη v).comp contMDiff_snd
  have hg : ContMDiff F 𝓘(ℝ) ∞ g := (hκ v).comp contMDiff_snd
  have ht : ContMDiff F 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℂ × M → ℝ) := contMDiff_fst
  have he : (fun p : ℝ × ℂ × M ↦ (η p.2.1 p.2.2 + p.1 • κ p.2.1 p.2.2) v) =
      f + Prod.fst * g := by
    funext p
    rw [add_apply,smul_apply,smul_eq_mul,Pi.add_apply,Pi.mul_apply]
  rw [he]
  exact hf.add (ht.mul hg)

variable [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}

/-- Differentiate the Hamiltonian coefficient of the actual seeded geometry. -/
theorem blockSeedFloerGeometry_form_hasDerivAt (r : ℕ)
    (D : FloerGeometry (form := form) L) {n : ℕ} (hn : 2 ≤ n)
    (X : Fin (n+1) → O) (d : PolygonDomain n) (z : ℂ) (x : M) (v : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((blockSeedFloerGeometry r (fun w x ↦ η w x + s • κ w x)
      (blockSeedDirection_smooth η κ hη hκ s) D).polygonData n X d).hamiltonianForm z x v)
      (blockSeedHamiltonian r κ d z x v) t := by
  have hEq : (fun s : ℝ ↦ ((blockSeedFloerGeometry r (fun w x ↦ η w x + s • κ w x)
      (blockSeedDirection_smooth η κ hη hκ s) D).polygonData n X d).hamiltonianForm z x v) =
      fun s ↦ (D.polygonData n X d).hamiltonianForm z x v +
        blockSeedHamiltonian r (fun w x ↦ η w x + s • κ w x) d z x v := by
    funext s
    rw [blockSeedFloerGeometry_stable_form _ _ _ _ hn,add_apply]
  rw [hEq]
  exact (blockSeedHamiltonian_hasDerivAt r η κ d z x v t).const_add _

end JainFirst.NativeInterface.V2
