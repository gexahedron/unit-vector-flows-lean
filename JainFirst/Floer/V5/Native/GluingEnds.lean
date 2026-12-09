module

public import JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5_1.Geometry
import all JainFirst.Floer.V5_1.Native
import all JainFirst.Floer.V5.Geometry

/-!
# The native transverse-corner equation on gluing tails

The interior Hamiltonian vanishes as a function of the target on each sufficiently long
end. Its Hamiltonian vector fields therefore vanish there, for every off-shell map.
Combining this fact with `MatchesEnds` identifies the actual nonlinear equation and
its first variations with the zero-Hamiltonian corner equation. No chord tube or
Hamiltonian asymptotic operator is needed.

These results discharge the end-model reduction within the V5.1 `native_gluing` card.
They do not assert decay, a uniform splice estimate, or inverse gluing.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V5.NativeGluing

open V5_1

variable {V E : Type} [Fintype V] [Fintype E]
  {G : Graph V E} {g : TorusPlacement E} (D : HybridFloerGeometry G g)
  (K : InteriorHamiltonians (E := E))

/-- The ordered-pair structure on a local end, with the output corner at zero. -/
def endStructure {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (i : Fin (n + 1)) (t : ℝ) :=
  if i = 0 then D.pairJ (X 0) (X (Fin.last n)) t
  else D.pairJ (X ⟨i.val - 1, by omega⟩) (X i) t

/-- The actual perturbed polygon residual, before choosing a Banach completion. -/
def polygonResidual {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) (u : ℂ → (Dart E → UnitSphere)) (w : ℂ) :
    Dart E → EuclideanSpace ℝ (Fin 2) :=
  (polygonData D K n X d).derivative u w Complex.I -
    (polygonData D K n X d).complexStructure w (u w)
      ((polygonData D K n X d).derivative u w 1)

/-- The unperturbed transverse-intersection residual in the same native tangent coordinates. -/
def cornerResidual {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (i : Fin (n + 1)) (t : ℝ) (u : ℂ → (Dart E → UnitSphere)) (w : ℂ) :
    Dart E → EuclideanSpace ℝ (Fin 2) :=
  mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u w Complex.I -
    endStructure D X i t (u w)
      (mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u w (1 : ℂ))

/-- Vanishing of both target Hamiltonians removes the perturbation from every derivative.
The hypothesis is equality of functions, not vanishing at the image of one map. -/
theorem derivative_eq_mfderiv_of_zero {n : ℕ} (X : Fin (n + 1) → Option V2.Label)
    (d : PolygonDomain n) (w : ℂ)
    (hzero : ∀ p, K.realPart n X d w p = 0 ∧ K.imagPart n X d w p = 0)
    (u : ℂ → (Dart E → UnitSphere)) (v : ℂ) :
    (polygonData D K n X d).derivative u w v =
      mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u w v := by
  have hr : (polygonData D K n X d).hamiltonianReal w = fun _ ↦ 0 :=
    funext fun p ↦ (hzero p).1
  have hi : (polygonData D K n X d).hamiltonianImag w = fun _ ↦ 0 :=
    funext fun p ↦ (hzero p).2
  simp only [PolygonData.derivative, hr, hi,
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, smul_zero, sub_zero]

/-- One cutoff identifies the nonlinear equation on the whole target and for every map.
The same cutoff works for all source directions in a first variation. -/
theorem exists_end_model (hK : InteriorSupported D K) (hJ : MatchesEnds D)
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (i : Fin (n + 1)) :
    ∃ R > (0 : ℝ), ∀ s t,
      (s, t) ∈ endHalfStrip (decide (i = 0)) → R < |s| →
      let w := ((polygonData D K n X d).endChart i).toFun (s, t)
      (∀ u v, (polygonData D K n X d).derivative u w v =
        mfderiv 𝓘(ℝ, ℂ) (sphereProductModel (Dart E)) u w v) ∧
      (polygonData D K n X d).complexStructure w = endStructure D X i t ∧
      ∀ u, polygonResidual D K X d u w = cornerResidual D X i t u w := by
  obtain ⟨RK, hRK, hz⟩ := hK.2.1 n X d i
  obtain ⟨RJ, hRJ, hj⟩ := hJ n X d i
  refine ⟨max RK RJ, lt_max_of_lt_left hRK, ?_⟩
  intro s t hst hs
  have hsK := lt_of_le_of_lt (le_max_left RK RJ) hs
  have hsJ := lt_of_le_of_lt (le_max_right RK RJ) hs
  let w := ((polygonData D K n X d).endChart i).toFun (s, t)
  have hd := derivative_eq_mfderiv_of_zero D K X d w (hz s t hst hsK)
  have hc : (polygonData D K n X d).complexStructure w = endStructure D X i t :=
    hj s t hst hsJ
  refine ⟨hd, hc, ?_⟩
  intro u
  change (polygonData D K n X d).derivative u w Complex.I -
    (polygonData D K n X d).complexStructure w (u w)
      ((polygonData D K n X d).derivative u w 1) = _
  rw [hd u Complex.I, hd u 1, hc]
  rfl

/-- First variations in the map, with the domain and end chart fixed, have the homogeneous
formula. No differentiability of the family is needed for this equality of derivatives. -/
theorem exists_end_linearization {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hK : InteriorSupported D K) (hJ : MatchesEnds D)
    (n : ℕ) (X : Fin (n + 1) → Option V2.Label) (d : PolygonDomain n)
    (i : Fin (n + 1)) :
    ∃ R > (0 : ℝ), ∀ s t,
      (s, t) ∈ endHalfStrip (decide (i = 0)) → R < |s| →
      ∀ (u : B → ℂ → (Dart E → UnitSphere)) (b : B),
        let w := ((polygonData D K n X d).endChart i).toFun (s, t)
        fderiv ℝ (fun a ↦ polygonResidual D K X d (u a) w) b =
          fderiv ℝ (fun a ↦ cornerResidual D X i t (u a) w) b := by
  obtain ⟨R, hR, hm⟩ := exists_end_model D K hK hJ n X d i
  refine ⟨R, hR, ?_⟩
  intro s t hst hs u b
  exact congrArg (fun f ↦ fderiv ℝ f b) (funext fun a ↦ (hm s t hst hs).2.2 (u a))

/-- Every component of an actual perturbed native tree solves the homogeneous corner
equation on its long ends, for its own local labels and actual end chart. -/
theorem tree_end_equation (hK : InteriorSupported D K) (hJ : MatchesEnds D)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (F : FlowData (V := V) (E := E))
    {n : ℕ} {X : Fin (n + 1) → Option V2.Label}
    {x : ∀ i : Fin n, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last n))}
    (u : V5_1.TreeConfiguration D K φ F X x z) (v : Fin (u.val.shape.extraVertices + 1))
    (i : Fin (u.val.shape.arity v + 1)) :
    ∃ R > (0 : ℝ), ∀ s t,
      (s, t) ∈ endHalfStrip (decide (i = 0)) → R < |s| →
      let Y := X ∘ u.val.shape.position v
      let w := ((polygonData D K _ Y (u.val.domain v)).endChart i).toFun (s, t)
      w ∈ openDisc → cornerResidual D Y i t (closedExtension (u.val.map v)) w = 0 := by
  obtain ⟨R, hR, hm⟩ := exists_end_model D K hK hJ _
    (X ∘ u.val.shape.position v) (u.val.domain v) i
  refine ⟨R, hR, ?_⟩
  intro s t hst hs
  dsimp only
  intro hw
  rw [← (hm s t hst hs).2.2]
  exact sub_eq_zero.mpr ((u.property.2.2.1 v).2.1 _ hw)

end JainFirst.Floer.V5.NativeGluing
