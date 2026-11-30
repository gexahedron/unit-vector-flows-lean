module

public import JainFirst.Native.BlockC2Equation
public import JainFirst.StripBubble3Tangent
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.StripBubble3ManifoldJets
import all Mathlib.Topology.VectorBundle.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Intrinsic first-jet limits on closed block source sets

Canonical chart first jets recover the actual tangent bundle derivatives and
pass the unperturbed block equation to the limit. The source may meet either
closed boundary edge. These are derivative-limit lemmas with all convergence
and differentiability inputs stated explicitly.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- First canonical within jets give convergence in the actual block tangent bundle. -/
theorem block_tendsto_tangentWithin_of_first_jets
    {u : ℕ → ℂ → (Fin 3 → UnitSphere)} {v : ℂ → (Fin 3 → UnitSphere)}
    {S : Set ℂ} {z : ℂ} (hS : UniqueDiffWithinAt ℝ S z)
    (hu : ∀ᶠ n in atTop, MDifferentiableWithinAt 𝓘(ℝ, ℂ) vertexModel (u n) S z)
    (hv : MDifferentiableWithinAt 𝓘(ℝ, ℂ) vertexModel v S z)
    (hval : Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hder : Tendsto
      (fun n ↦ fderivWithin ℝ (extChartAt vertexModel (v z) ∘ u n) S z) atTop
      (𝓝 (fderivWithin ℝ (extChartAt vertexModel (v z) ∘ v) S z))) (a : ℂ) :
    Tendsto (fun n ↦ (⟨u n z, mfderivWithin 𝓘(ℝ, ℂ) vertexModel (u n) S z a⟩ :
      TangentBundle vertexModel (Fin 3 → UnitSphere))) atTop
      (𝓝 ⟨v z, mfderivWithin 𝓘(ℝ, ℂ) vertexModel v S z a⟩) := by
  let T := trivializationAt (Fin 3 → EuclideanSpace ℝ (Fin 2))
    (TangentSpace vertexModel) (v z)
  have hzT : v z ∈ T.baseSet := mem_chart_source _ (v z)
  have hread (f : ℂ → (Fin 3 → UnitSphere))
      (hf : MDifferentiableWithinAt 𝓘(ℝ, ℂ) vertexModel f S z)
      (hfT : f z ∈ T.baseSet) :
      (T (⟨f z, mfderivWithin 𝓘(ℝ, ℂ) vertexModel f S z a⟩ :
        TangentBundle vertexModel (Fin 3 → UnitSphere))).2 =
        fderivWithin ℝ (extChartAt vertexModel (v z) ∘ f) S z a := by
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ T hfT,
      TangentBundle.continuousLinearMapAt_trivializationAt hfT]
    have hc := mfderivWithin_comp (u := univ) z
      (mdifferentiableAt_extChartAt hfT).mdifferentiableWithinAt hf
      (mapsTo_univ _ _) hS.uniqueMDiffWithinAt
    rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hc
    exact (DFunLike.congr_fun hc a).symm
  apply (T.tendsto_nhds_iff (T.mem_source.2 hzT)).2
  refine ⟨hval, ?_⟩
  rw [hread v hv hzT]
  refine (((ContinuousLinearMap.apply ℝ _ a).continuous.tendsto _).comp hder).congr' ?_
  filter_upwards [hu, hval.eventually (T.open_baseSet.mem_nhds hzT)] with n hn hnT
  exact (hread (u n) hn hnT).symm

/-- Canonical first-jet convergence passes the actual J0 equation to a closed-source limit. -/
theorem block_within_cr_of_first_jets
    {u : ℕ → ℂ → (Fin 3 → UnitSphere)} {v : ℂ → (Fin 3 → UnitSphere)}
    {S : Set ℂ} {z : ℂ} (hS : UniqueDiffWithinAt ℝ S z)
    (hu : ∀ n, MDifferentiableWithinAt 𝓘(ℝ, ℂ) vertexModel (u n) S z)
    (hv : MDifferentiableWithinAt 𝓘(ℝ, ℂ) vertexModel v S z)
    (hval : Tendsto (fun n ↦ u n z) atTop (𝓝 (v z)))
    (hder : Tendsto
      (fun n ↦ fderivWithin ℝ (extChartAt vertexModel (v z) ∘ u n) S z) atTop
      (𝓝 (fderivWithin ℝ (extChartAt vertexModel (v z) ∘ v) S z)))
    (hCR : ∀ n, mfderivWithin 𝓘(ℝ, ℂ) vertexModel (u n) S z I =
      potentialProductStructure (Fin 3) (u n z)
        (mfderivWithin 𝓘(ℝ, ℂ) vertexModel (u n) S z (1 : ℂ))) :
    mfderivWithin 𝓘(ℝ, ℂ) vertexModel v S z I =
      potentialProductStructure (Fin 3) (v z)
        (mfderivWithin 𝓘(ℝ, ℂ) vertexModel v S z (1 : ℂ)) := by
  let p := v z
  let χ := extChartAt vertexModel p
  let J := potentialProductStructure (Fin 3)
  have hp : v z ∈ χ.source := mem_extChartAt_source p
  have hχ : MDifferentiableAt vertexModel
      𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 2)) χ (v z) :=
    mdifferentiableAt_extChartAt (I := vertexModel) (x := p)
      (by simpa only [χ, extChartAt_source] using hp)
  have hχlim : Tendsto (fun n ↦ χ (u n z)) atTop (𝓝 (χ (v z))) :=
    hχ.continuousAt.tendsto.comp hval
  have hA : ContinuousAt
      (fun q : ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2)) ↦ J.inChart p q.2)
      (0, χ (v z)) := by
    have hc : ContinuousAt (J.inChart p) (χ (v z)) :=
      (J.contDiffOn_inChart p).continuousOn.continuousAt
        ((isOpen_extChartAt_target p).mem_nhds (χ.map_source hp))
    exact hc.comp (f := Prod.snd) (continuousAt_snd (p := (0, χ (v z))))
  have heq : ∀ᶠ n in atTop, fderivWithin ℝ (χ ∘ u n) S z I =
      J.inChart p (χ (u n z)) (fderivWithin ℝ (χ ∘ u n) S z 1) + (0 : ℝ) •
        (0 : Fin 3 → EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [hval.eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with n hn
    simpa only [zero_smul, add_zero] using
      HigherConvergence.extChart_cauchyRiemann hS (hu n) hn J (hCR n)
  have hcr := cauchyRiemann_of_rescaled_equations
    (t := fun _ : ℕ ↦ (0 : ℝ)) (ε := fun _ : ℕ ↦ (0 : ℝ)) (b := 0)
    (J := fun q : ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2)) ↦ J.inChart p q.2)
    (X := fun _ ↦ (0 : Fin 3 → EuclideanSpace ℝ (Fin 2)))
    tendsto_const_nhds tendsto_const_nhds hA continuousAt_const hχlim hder heq
  let d : ℂ →L[ℝ] TangentSpace vertexModel (v z) :=
    mfderivWithin 𝓘(ℝ, ℂ) vertexModel v S z
  let dχ : TangentSpace vertexModel (v z) →L[ℝ]
      (Fin 3 → EuclideanSpace ℝ (Fin 2)) :=
    mfderiv vertexModel 𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 2)) χ (v z)
  have hc (a : ℂ) : fderivWithin ℝ (χ ∘ v) S z a = dχ (d a) := by
    have h := mfderivWithin_comp (u := univ) z hχ.mdifferentiableWithinAt hv
      (mapsTo_univ _ _) hS.uniqueMDiffWithinAt
    rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at h
    exact DFunLike.congr_fun h a
  have hi : mfderivWithin 𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 2)) vertexModel
      χ.symm (range vertexModel) (χ (v z)) (dχ (d 1)) = d 1 :=
    DFunLike.congr_fun (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hp) (d 1)
  have hJ := J.inChart_extChartAt_apply_eq_mfderiv p hp (dχ (d 1))
  change J.inChart p (χ (v z)) (dχ (d 1)) =
    dχ (J (v z) (mfderivWithin 𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 2)) vertexModel
      χ.symm (range vertexModel) (χ (v z)) (dχ (d 1)))) at hJ
  rw [hi] at hJ
  apply (isInvertible_mfderiv_extChartAt hp).injective
  change dχ (d I) = dχ (J (v z) (d 1))
  rw [← hc I, ← hJ, ← hc 1]
  exact hcr

end JainFirst.Native.Slice.Block
