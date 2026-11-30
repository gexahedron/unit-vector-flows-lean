module

public import JainFirst.Native.BlockC2Higher
public import JainFirst.StripCompactnessFreezing
import all JainFirst.Native.BlockC2Higher
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.StripBubble3ManifoldJets
import all JainFirst.Floer.Strip

/-!
# The actual unperturbed equation on the concentration limit

Canonical first-jet convergence passes the literal native equation to the
smooth interior limit. The limit equation is transported back through the
actual target chart derivative, whose inverse is already checked in Tau Ceti.
The extraction theorem below has no convergence or regularity premise: its
only sequence assumption is the actual uniform native energy bound.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem block_limit_equation {t : ℝ} {input output : Chord t}
    (u : ℕ → NativeInterface.Strip input output) (Z : Finset ℂ)
    (v : ℂ → (Fin 3 → UnitSphere))
    (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ ↑Z))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
      ∃ C, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (blockAmbient ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    {z : ℂ} (hz : z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) :
    mfderiv 𝓘(ℝ, ℂ) vertexModel v z I = potentialProductStructure (Fin 3) (v z)
      (mfderiv 𝓘(ℝ, ℂ) vertexModel v z (1 : ℂ)) := by
  let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)
  have hΩ : IsOpen Ω :=
    (isOpen_Ioo.preimage continuous_im).inter Z.finite_toSet.isClosed.isOpen_compl
  have hsmooth := block_interior_smooth u Z v hv hval hgrad
  have hI := block_higher_interior u Z v hv hval hgrad
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) vertexModel v z :=
    (hsmooth.contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt (by simp)
  have humd (n : ℕ) : MDifferentiableAt 𝓘(ℝ, ℂ) vertexModel (u n).complexMap z :=
    ((u n).complexMap_smoothOn (Ω := Ω) (fun _ h ↦ h.1)).contMDiffAt
      (hΩ.mem_nhds hz) |>.mdifferentiableAt (by simp)
  let p := v z
  let χ := extChartAt vertexModel p
  let J := potentialProductStructure (Fin 3)
  have hp : v z ∈ χ.source := mem_extChartAt_source p
  have hχ : MDifferentiableAt vertexModel
      𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 2)) χ (v z) :=
    mdifferentiableAt_extChartAt (I := vertexModel) (x := p)
      (by simpa only [χ, extChartAt_source] using hp)
  have hlim := hval.tendsto_at (show z ∈ complexStrip \ (Z : Set ℂ) from
    ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
  have hχlim : Tendsto (fun n ↦ χ ((u n).complexMap z)) atTop (𝓝 (χ (v z))) :=
    hχ.continuousAt.tendsto.comp hlim
  have hjet := (hI p {z} isCompact_singleton (by
    intro w hw
    rcases hw with rfl
    exact ⟨hz, hp⟩) 1).tendsto_at (mem_singleton z)
  let L := continuousMultilinearCurryFin1 ℝ ℂ (Fin 3 → EuclideanSpace ℝ (Fin 2))
  have hL (f : ℂ → (Fin 3 → EuclideanSpace ℝ (Fin 2))) :
      L (iteratedFDeriv ℝ 1 f z) = fderiv ℝ f z := by
    ext a
    simp [L]
  have hder : Tendsto (fun n ↦ fderiv ℝ (χ ∘ (u n).complexMap) z) atTop
      (𝓝 (fderiv ℝ (χ ∘ v) z)) := by
    simpa only [Function.comp_def, hL] using L.continuous.tendsto _ |>.comp hjet
  have hA : ContinuousAt
      (fun q : ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2)) ↦ J.inChart p q.2)
      (0, χ (v z)) := by
    have hc : ContinuousAt (J.inChart p) (χ (v z)) :=
      (J.contDiffOn_inChart p).continuousOn.continuousAt
        ((isOpen_extChartAt_target p).mem_nhds (χ.map_source hp))
    exact hc.comp (f := Prod.snd)
      (continuousAt_snd (p := (0, χ (v z))))
  have heq : ∀ᶠ n in atTop,
      fderivWithin ℝ (χ ∘ (u n).complexMap) univ z I =
        J.inChart p (χ ((u n).complexMap z))
          (fderivWithin ℝ (χ ∘ (u n).complexMap) univ z 1) + (0 : ℝ) •
            (0 : Fin 3 → EuclideanSpace ℝ (Fin 2)) := by
    filter_upwards [hlim.eventually ((isOpen_extChartAt_source p).mem_nhds hp)] with n hn
    have hcr := (u n).complexMap_equation stripData_hamiltonian hz.1
    rw [block_freezeSmooth] at hcr
    have h := HigherConvergence.extChart_cauchyRiemann
      (uniqueDiffWithinAt_univ (𝕜 := ℝ) (x := z)) (humd n).mdifferentiableWithinAt
      hn J (by simpa only [mfderivWithin_univ] using hcr)
    simpa only [zero_smul, add_zero] using h
  have hcr := cauchyRiemann_of_rescaled_equations
    (t := fun _ : ℕ ↦ (0 : ℝ)) (ε := fun _ : ℕ ↦ (0 : ℝ)) (b := 0)
    (J := fun q : ℝ × (Fin 3 → EuclideanSpace ℝ (Fin 2)) ↦ J.inChart p q.2)
    (X := fun _ ↦ (0 : Fin 3 → EuclideanSpace ℝ (Fin 2)))
    tendsto_const_nhds tendsto_const_nhds hA continuousAt_const hχlim
    (by simpa only [fderivWithin_univ] using hder) heq
  simp only [fderivWithin_univ] at hcr
  let d : ℂ →L[ℝ] TangentSpace vertexModel (v z) :=
    mfderiv 𝓘(ℝ, ℂ) vertexModel v z
  let dχ : TangentSpace vertexModel (v z) →L[ℝ]
      (Fin 3 → EuclideanSpace ℝ (Fin 2)) :=
    mfderiv vertexModel 𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 2)) χ (v z)
  have hc (a : ℂ) : fderiv ℝ (χ ∘ v) z a = dχ (d a) := by
    have h := mfderiv_comp z hχ hmd
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h a
  have hi : mfderivWithin 𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 2)) vertexModel
      χ.symm (range vertexModel) (χ (v z)) (dχ (d 1)) = d 1 :=
    DFunLike.congr_fun
      (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hp) (d 1)
  have hJ := J.inChart_extChartAt_apply_eq_mfderiv p hp (dχ (d (1 : ℂ)))
  change J.inChart p (χ (v z)) (dχ (d (1 : ℂ))) =
    dχ (J (v z) (mfderivWithin 𝓘(ℝ, Fin 3 → EuclideanSpace ℝ (Fin 2)) vertexModel
      χ.symm (range vertexModel) (χ (v z)) (dχ (d (1 : ℂ))))) at hJ
  rw [hi] at hJ
  apply (isInvertible_mfderiv_extChartAt hp).injective
  change dχ (d I) = dχ (J (v z) (d (1 : ℂ)))
  rw [← hc I, ← hJ, ← hc 1]
  exact hcr

/-- A native energy bound gives a smooth actual J0 solution off finitely many
concentration points, with the literal equation, both labels and compact gradient bounds. -/
theorem exists_block_solution_concentration_subseq (t : ℝ) :
    ∃ ε > 0, ∀ {input output : Chord t} (u : ℕ → NativeInterface.Strip input output)
      {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → (Fin 3 → UnitSphere)),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * ε ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          ε ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        ContinuousOn v (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop
          (complexStrip \ ↑Z) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 0 → v z ∈ vertexTorus t) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 1 → v z ∈ trine) ∧
        ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞ v
          ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∧
        (∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z,
          mfderiv 𝓘(ℝ, ℂ) vertexModel v z I = potentialProductStructure (Fin 3) (v z)
            (mfderiv 𝓘(ℝ, ℂ) vertexModel v z (1 : ℂ))) ∧
        ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
          ∃ C, ∀ n, ∀ z ∈ K,
            ‖fderivWithin ℝ (blockAmbient ∘ (u (σ n)).complexMap) complexStrip z‖ ≤ C := by
  obtain ⟨ε, hε, hsub⟩ := exists_block_native_concentration_subseq t
  refine ⟨ε, hε, ?_⟩
  intro input output u A hA
  obtain ⟨σ, Z, v, hσ, hZS, hcost, hmass, hv, hval, hlow, hupp, hgrad⟩ := hsub u hA
  exact ⟨σ, Z, v, hσ, hZS, hcost, hmass, hv, hval, hlow, hupp,
    block_interior_smooth (fun n ↦ u (σ n)) Z v hv hval hgrad,
    fun _ hz ↦ block_limit_equation (fun n ↦ u (σ n)) Z v hv hval hgrad hz, hgrad⟩

end JainFirst.Native.Slice.Block
