module

public import JainFirst.Floer.V5.Native.RegularityHamiltonian
public import JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5.Native.RegularityHamiltonian
import all JainFirst.Floer.V5_1.Regularity
import all JainFirst.Floer.V5_1.Geometry
import all JainFirst.Floer.V5.Geometry
import all JainFirst.Floer.Polygon

/-!
# The interior perturbation leaves the actual native end operator unchanged

Vanishing of K as a fibre function kills its Hamiltonian vector fields. Therefore
the perturbed derivative and the full CR residual agree with the original H = 0
polygon datum for every off-shell map at such a domain point. `InteriorSupported`
supplies this equality on the actual long strip-like ends and boundary collars.

Equality for every off-shell map also proves equality of the derivatives in any
Banach family and residual frame. This is an identity of the actual geometric
residuals, not an assumed comparison between separately chosen end operators. It
does not prove differentiability of the nonlinear section or a spectral gap.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped Manifold Topology

namespace JainFirst.Floer.V5.Native

open V5_1

set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E))

/-- Fibrewise zero Hamiltonians give exactly the H = 0 geometric derivative. -/
theorem polygon_derivative_eq_of_zeroHamiltonians
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) (z : ℂ)
    (hzero : ∀ p, K.realPart n X d z p = 0 ∧ K.imagPart n X d z p = 0)
    (u : ℂ → (Dart E → UnitSphere)) (v : ℂ) :
    (polygonData D K n X d).derivative u z v = (D.polygonData n X d).derivative u z v := by
  have hs : K.realPart n X d z = fun _ ↦ 0 := funext fun p ↦ (hzero p).1
  have ht : K.imagPart n X d z = fun _ ↦ 0 := funext fun p ↦ (hzero p).2
  simp only [PolygonData.derivative, polygonData, HybridFloerGeometry.polygonData,
    hs, ht]

/-- The entire off-shell residual, rather than only its value on solutions, is unchanged. -/
theorem polygon_residual_eq_of_zeroHamiltonians
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n) (z : ℂ)
    (hzero : ∀ p, K.realPart n X d z p = 0 ∧ K.imagPart n X d z p = 0) :
    (fun u ↦ polygonResidual (polygonData D K n X d) u z) =
      (fun u ↦ polygonResidual (D.polygonData n X d) u z) := by
  funext u
  simp only [polygonResidual, polygon_derivative_eq_of_zeroHamiltonians D K n X d z hzero]
  rfl

/-- The support condition proves equality with H = 0 on the actual long native ends. -/
theorem polygon_residual_eq_on_ends (hK : InteriorSupported D K)
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (i : Fin (n + 1)) :
    ∃ R > (0 : ℝ), ∀ s t,
      (s, t) ∈ endHalfStrip (decide (i = 0)) → R < |s| →
      (fun u ↦ polygonResidual (polygonData D K n X d) u
        (((D.polygon n X d).endChart i).toFun (s, t))) =
      (fun u ↦ polygonResidual (D.polygonData n X d) u
        (((D.polygon n X d).endChart i).toFun (s, t))) := by
  obtain ⟨R, hR, hzero⟩ := hK.2.1 n X d i
  exact ⟨R, hR, fun s t hst hs ↦
    polygon_residual_eq_of_zeroHamiltonians D K n X d _ (hzero s t hst hs)⟩

/-- Equality also holds on the actual boundary collars, for all off-shell maps. -/
theorem polygon_residual_eq_on_boundary_collars (hK : InteriorSupported D K)
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (z : ℂ) (hz : z ∈ d.surface ∩ discBoundary) :
    ∃ U ∈ 𝓝[d.surface] z, ∀ w ∈ U,
      (fun u ↦ polygonResidual (polygonData D K n X d) u w) =
        (fun u ↦ polygonResidual (D.polygonData n X d) u w) := by
  obtain ⟨U, hU, hzero⟩ := hK.1 n X d z hz
  exact ⟨U, hU, fun w hw ↦ polygon_residual_eq_of_zeroHamiltonians D K n X d w (hzero w hw)⟩

/-- Every Banach-family first derivative has exactly the same end expression as H = 0.
The same, possibly varying, residual frame is used on both sides. -/
theorem end_residual_fderiv_eq (hK : InteriorSupported D K)
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (i : Fin (n + 1))
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (u : B → ℂ → (Dart E → UnitSphere))
    (frame : B → AmbientModel E →L[ℝ] AmbientModel E) :
    ∃ R > (0 : ℝ), ∀ s t,
      (s, t) ∈ endHalfStrip (decide (i = 0)) → R < |s| → ∀ b,
      fderiv ℝ (fun c ↦ frame c (polygonResidual (polygonData D K n X d) (u c)
        (((D.polygon n X d).endChart i).toFun (s, t)))) b =
      fderiv ℝ (fun c ↦ frame c (polygonResidual (D.polygonData n X d) (u c)
        (((D.polygon n X d).endChart i).toFun (s, t)))) b := by
  obtain ⟨R, hR, heq⟩ := polygon_residual_eq_on_ends D K hK n X d i
  refine ⟨R, hR, fun s t hst hs b ↦ ?_⟩
  have h : (fun c ↦ frame c (polygonResidual (polygonData D K n X d) (u c)
      (((D.polygon n X d).endChart i).toFun (s, t)))) =
      (fun c ↦ frame c (polygonResidual (D.polygonData n X d) (u c)
        (((D.polygon n X d).endChart i).toFun (s, t)))) := by
    funext c
    exact congrArg (frame c) (congrFun (heq s t hst hs) (u c))
  rw [h]

end JainFirst.Floer.V5.Native
