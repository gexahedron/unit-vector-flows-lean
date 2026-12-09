module

public import JainFirst.Floer.V5.Cards.Morse3Products
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The product metric and the separated sum

The product of two negative-gradient fields is the negative gradient of the sum for
the actual product metric. Together with `morseSmale_unique_minimum_prod`, this is the
product-metric version of the binary Morse--Smale construction.
-/

public noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5.Morse3

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ N]

/-- For the product metric the negative-gradient equation splits into the two factor
equations. The vector on the left is the actual product field `(A, B)`. -/
theorem product_metric_equation {f : M → ℝ} {g : N → ℝ}
    (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f) (hg : MDifferentiable 𝓘(ℝ, F) 𝓘(ℝ) g)
    (b : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun p : M ↦ TangentSpace 𝓘(ℝ, E) p))
    (c : ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun q : N ↦ TangentSpace 𝓘(ℝ, F) q))
    (A : (p : M) → TangentSpace 𝓘(ℝ, E) p)
    (B : (q : N) → TangentSpace 𝓘(ℝ, F) q)
    (hb : ∀ p v, b.inner p (A p) v = -mvfderiv 𝓘(ℝ, E) f p v)
    (hc : ∀ q w, c.inner q (B q) w = -mvfderiv 𝓘(ℝ, F) g q w)
    (p : M × N) (v : TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, F)) p) :
    (b.prodTangentSpace c).inner p (A p.1, B p.2) v =
      -mvfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (f ∘ Prod.fst + g ∘ Prod.snd) p v := by
  rw [ContMDiffRiemannianMetric.prodTangentSpace_inner]
  simp only [Manifold.tangentSpaceProdEquiv_apply]
  rw [hb, hc, mvfderiv_comp_fst_add_comp_snd_apply (hf p.1) (hg p.2)]
  ring

end JainFirst.Floer.V5.Morse3
