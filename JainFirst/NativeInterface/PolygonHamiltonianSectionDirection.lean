module

public import JainFirst.Floer.PolygonHamiltonianDirection
public import JainFirst.NativeInterface.PolygonSmoothCore

/-! The completed derivative in a scalar Hamiltonian parameter computes the
actual framed and weighted Hamiltonian vector field. Its values are fixed by
the native affine dependence on that parameter. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {X E H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {form : SmoothTwoForm I M}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- For a fixed map and frame the native affine parameter derivative is
computed in the original (L^p) target, with the full cylindrical weight. -/
theorem polygonHamiltonianParameterDerivative_ae (hS : S.Valid d)
    (Q : Floer.PolygonData d form) (Q' : ℝ → Floer.PolygonData d form)
    (u : ℂ → M) (F : ∀ w, TangentSpace I (u w) ≃L[ℝ] E) (K : ℂ → M → ℝ)
    (hKregular : ∀ w ∈ Floer.openDisc, MDifferentiableAt I 𝓘(ℝ) (K w) (u w))
    (hJ : ∀ r w, w ∈ Floer.openDisc → (Q' r).complexStructure w = Q.complexStructure w)
    (hK : ∀ r w, w ∈ Floer.openDisc → ∀ x v,
      (Q' r).hamiltonianForm w x v = Q.hamiltonianForm w x v +
        r * Floer.sourceTransverseCovector (S.first w) v * K w x)
    (sectionMap : ℝ × X → PolygonLp (V := E) S p) (b : X)
    {A : ℝ × X →L[ℝ] PolygonLp (V := E) S p} (hA : HasFDerivAt sectionMap A (0, b))
    (hSection : ∀ r, (sectionMap (r, b) : ℂ → E) =ᵐ[S.measure] fun w ↦
      S.weight w • F w ((Q' r).residualAlong u w (S.first w))) :
    (A (1, 0) : ℂ → E) =ᵐ[S.measure] fun w ↦ - (S.weight w • F w (form.hamiltonianVectorField (K w) (u w))) := by
  let g (w : ℂ) : E := - (S.weight w • F w (form.hamiltonianVectorField (K w) (u w)))
  let f (w : ℂ) : E := S.weight w • F w (Q.residualAlong u w (S.first w))
  have hpoint (r : ℝ) : (sectionMap (r, b) : ℂ → E) =ᵐ[S.measure] fun w ↦ f w + r • g w := by
    filter_upwards [hSection r, ae_mem_polygonOpenDisc S] with w hw hd
    have hwd := DiscBoundaryExpansion.openDisc_subset_surface d hd
    rw [hw, Floer.PolygonData.residualAlong_eq_sub_of_transverseHamiltonian Q (Q' r) u hwd
      (S.first_ne_zero_of_valid hS hwd) (K w) (hKregular w hd) r (hJ r w hd) (hK r w hd)]
    simp only [f, g, map_sub, map_smul, smul_sub, smul_neg, smul_smul]
    rw [mul_comm (S.weight w) r, sub_eq_add_neg]
  let slope := sectionMap (1, b) - sectionMap (0, b)
  have hslope : (slope : ℂ → E) =ᵐ[S.measure] g := by
    filter_upwards [Lp.coeFn_sub (sectionMap (1,b)) (sectionMap (0,b)), hpoint 1, hpoint 0]
      with w ha h₁ h₀
    change (sectionMap (1,b) - sectionMap (0,b)) w = g w
    rw [ha]
    simp only [Pi.sub_apply, h₁, h₀, one_smul, zero_smul, add_zero, add_sub_cancel_left]
  have haffine (r : ℝ) : sectionMap (r, b) = sectionMap (0, b) + r • slope := by
    apply Lp.ext
    filter_upwards [hpoint r, hpoint 0, hslope,
      Lp.coeFn_add (sectionMap (0,b)) (r • slope), Lp.coeFn_smul r slope] with w h₁ h₀ hγ h₂ h₃
    simp only [h₁, h₂, h₃, Pi.add_apply, Pi.smul_apply, h₀, hγ, zero_smul, add_zero]
  have hparam : HasDerivAt (fun t : ℝ ↦ (t,b)) ((1 : ℝ), (0 : X)) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).prodMk (hasFDerivAt_const b (0 : ℝ))).hasDerivAt
  have h₁ : HasDerivAt (fun t : ℝ ↦ sectionMap (t,b)) (A (1,0)) 0 :=
    hA.comp_hasDerivAt 0 hparam
  have h₂ : HasDerivAt (fun t : ℝ ↦ sectionMap (t,b)) slope 0 := by
    have h : HasDerivAt (fun t : ℝ ↦ sectionMap (0,b) + t • slope) slope 0 := by
      simpa only [id_eq, one_smul] using
        ((hasDerivAt_id (0 : ℝ)).smul_const slope).const_add (sectionMap (0,b))
    exact h.congr_of_eventuallyEq (Eventually.of_forall haffine)
  rw [h₁.deriv.symm.trans h₂.deriv]
  exact hslope

end JainFirst.NativeInterface
