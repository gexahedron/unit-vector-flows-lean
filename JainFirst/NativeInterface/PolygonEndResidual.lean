module

public import JainFirst.Floer.PolygonResidualFrame
public import JainFirst.Floer.PolygonDataTransport
public import JainFirst.Floer.PerturbationConditions
public import JainFirst.DiscBoundaryExpansionEmbedding
import all JainFirst.Floer.PerturbationConditions

/-!
# The true perturbed polygon equation on a prescribed end

The normalized polygon representative pulls back to the actual strip equation.
Both Hamiltonian coefficients are read as one-forms before taking their vector
fields. Consequently fixed end data remain literally fixed when the domain moves.
-/

@[expose] public noncomputable section

open Function Filter Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}

namespace PolygonData

/-- The Hamiltonian vector of the actual one-form in a given source direction. -/
theorem derivative_eq_mfderiv_sub_hamiltonianForm (Q : PolygonData d form)
    (u : ℂ → M) {z : ℂ} (hz : z ∈ d.surface) (v : ℂ) :
    Q.derivative u z v = mfderiv 𝓘(ℝ, ℂ) I u z v -
      form.hamiltonianVectorField (fun x ↦ Q.hamiltonianForm z x v) (u z) := by
  have hreal : MDifferentiableAt I 𝓘(ℝ) (Q.hamiltonianReal z) (u z) := by
    have h := Q.smoothReal.comp (I := I) (s := univ)
      (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ ↦ show (z, x) ∈ d.surface ×ˢ (univ : Set M) from ⟨hz, mem_univ x⟩)
    exact (contMDiffOn_univ.1 h).mdifferentiableAt (by simp)
  have himag : MDifferentiableAt I 𝓘(ℝ) (Q.hamiltonianImag z) (u z) := by
    have h := Q.smoothImag.comp (I := I) (s := univ)
      (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ ↦ show (z, x) ∈ d.surface ×ˢ (univ : Set M) from ⟨hz, mem_univ x⟩)
    exact (contMDiffOn_univ.1 h).mdifferentiableAt (by simp)
  have hv : (fun x ↦ Q.hamiltonianForm z x v) =
      v.re • Q.hamiltonianReal z + v.im • Q.hamiltonianImag z := by
    funext x
    exact Q.hamiltonianForm_apply z x v
  rw [hv, form.hamiltonianVectorField_add (hreal.const_smul _) (himag.const_smul _),
    form.hamiltonianVectorField_const_smul, form.hamiltonianVectorField_const_smul,
    PolygonData.derivative, sub_add_eq_sub_sub]

end PolygonData

namespace FloerGeometry

variable {O : Type} {L : O → Set M}
  (D : FloerGeometry (form := form) L) (hD : D.MatchesEnds)
  (X : Fin (n + 1) → O) (d : PolygonDomain n) (u : ℂ → M)

/-- The derivative of the end-coordinate map in its original target fibre. -/
def polygonEndMapDerivative (u : ℂ → M) (e : ℝ × ℝ → ℂ) (z v : ℝ × ℝ) :
    TangentSpace I (u (e z)) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) I (u ∘ e) z v

include hD

/-- The normalized longitudinal/transverse perturbed derivatives are the literal
ones of the actual prescribed strip data. The direction is any real strip vector. -/
theorem derivative_endChart_eq
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface) (i : Fin (n + 1))
    {z : ℝ × ℝ} (hz : z ∈ interior (endHalfStrip (decide (i = 0)))) (v : ℝ × ℝ) :
    let Q := D.polygonData n X d
    let e := (Q.endChart i).toFun
    let pair := D.stripDataAtEnd X i
    Q.derivative u (e z) (fderiv ℝ e z v) =
      polygonEndMapDerivative u e z v -
        v.2 • form.hamiltonianVectorField (fun x ↦ pair.hamiltonian (z.2, x)) (u (e z)) := by
  dsimp only
  let Q := D.polygonData n X d
  let e := (Q.endChart i).toFun
  let pair := D.stripDataAtEnd X i
  have h0 : e z ∈ openDisc := (Q.endChart i).mapsTo_interior _ hz
  have hs := DiscBoundaryExpansion.openDisc_subset_surface d h0
  have hm : d.surface ∈ 𝓝 (e z) := mem_of_superset (Metric.isOpen_ball.mem_nhds h0)
    (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hu' := ((hu _ hs).mdifferentiableWithinAt (by simp)).mdifferentiableAt hm
  have he : DifferentiableAt ℝ e z :=
    (((Q.endChart i).smooth _ (interior_subset hz)).differentiableWithinAt
      (by simp)).differentiableAt (mem_interior_iff_mem_nhds.1 hz)
  have hchain := mfderiv_comp z hu' he.mdifferentiableAt
  rw [mfderiv_eq_fderiv] at hchain
  have hchainv : polygonEndMapDerivative u e z v =
      mfderiv 𝓘(ℝ, ℂ) I u (e z) (fderiv ℝ e z v) :=
    DFunLike.congr_fun hchain v
  have hv : (fun x ↦ Q.hamiltonianForm (e z) x (fderiv ℝ e z v)) =
      v.2 • (fun x ↦ pair.hamiltonian (z.2, x)) := by
    funext x
    have h := (hD n X d i z (interior_subset hz) x).1 v
    change (fderivWithin ℝ e (endHalfStrip (decide (i = 0))) z v).re *
        Q.hamiltonianReal (e z) x +
      (fderivWithin ℝ e (endHalfStrip (decide (i = 0))) z v).im *
        Q.hamiltonianImag (e z) x = v.2 * pair.hamiltonian (z.2, x) at h
    rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hz)] at h
    rw [PolygonData.hamiltonianForm_apply]
    exact h
  change Q.derivative u (e z) (fderiv ℝ e z v) =
    polygonEndMapDerivative u e z v -
      v.2 • form.hamiltonianVectorField (fun x ↦ pair.hamiltonian (z.2, x)) (u (e z))
  rw [Q.derivative_eq_mfderiv_sub_hamiltonianForm u hs, hv,
    form.hamiltonianVectorField_const_smul, hchainv]

/-- The normalized polygon residual is the actual transverse strip residual on
the end. The longitudinal strip convention is obtained by applying its complex
structure to this same expression. -/
theorem residualAlong_endChart_eq
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface) (i : Fin (n + 1))
    {z : ℝ × ℝ} (hz : z ∈ interior (endHalfStrip (decide (i = 0)))) :
    let Q := D.polygonData n X d
    let e := (Q.endChart i).toFun
    let pair := D.stripDataAtEnd X i
    Q.residualAlong u (e z) (fderiv ℝ e z (1, 0)) =
      polygonEndMapDerivative u e z (0, 1) -
        form.hamiltonianVectorField (fun x ↦ pair.hamiltonian (z.2, x)) (u (e z)) -
      pair.complexStructure.tangentEndomorphism (z.2, u (e z))
        (polygonEndMapDerivative u e z (1, 0)) := by
  dsimp only
  let Q := D.polygonData n X d
  let e := (Q.endChart i).toFun
  let pair := D.stripDataAtEnd X i
  have hJ := (hD n X d i z (interior_subset hz) (u (e z))).2
  change (Q.complexStructure (e z)).toEndomorphism (u (e z)) =
    pair.complexStructure.tangentEndomorphism (z.2, u (e z)) at hJ
  rw [PolygonData.residualAlong, ← (Q.endChart i).conformal z hz,
    D.derivative_endChart_eq hD X d u hu i hz (0, 1),
    D.derivative_endChart_eq hD X d u hu i hz (1, 0)]
  simp only [one_smul, zero_smul, sub_zero]
  exact congrArg (fun J ↦ polygonEndMapDerivative u e z (0, 1) -
    form.hamiltonianVectorField (fun x ↦ pair.hamiltonian (z.2, x)) (u (e z)) -
    J (polygonEndMapDerivative u e z (1, 0))) hJ

end FloerGeometry
end JainFirst.Floer
