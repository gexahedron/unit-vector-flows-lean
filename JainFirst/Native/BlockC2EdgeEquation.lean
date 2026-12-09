module

public import JainFirst.Native.BlockC2WithinJets
public import JainFirst.Native.BlockC2Higher
public import JainFirst.Native.BlockC2LimitArea
import all JainFirst.Native.BlockC2Higher
import all JainFirst.Native.BlockC2LimitArea
import all JainFirst.Native.BlockC2Bubbles
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.StripBubble3Boundary

/-!
# The actual limit equation up to both closed block edges

The same-sequence closed-edge jets pass the literal zero-Hamiltonian equation
to the smooth boundary limit. The holomorphic upper-edge half-turn preserves
the sign. No weak equation, boundary regularity or derivative convergence is
assumed in the final extraction theorem.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem block_edge_solution {t : ℝ} {input output : Chord t}
    (u : ℕ → NativeInterface.Strip input output) (Z : Finset ℂ)
    (v : ℂ → (Fin 3 → UnitSphere))
    (hv : ContinuousOn v (complexStrip \ ↑Z))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ ↑Z))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
      ∃ C, ∀ n, ∀ z ∈ K,
        ‖fderivWithin ℝ (blockAmbient ∘ (u n).complexMap) complexStrip z‖ ≤ C)
    (upper : Bool) (x : ℂ) (hx₀ : x.im = 0)
    (hx : boundaryAffine upper 0 1 x ∈ complexStrip \ ↑Z) :
    ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞
      (v ∘ boundaryAffine upper 0 1) (boundaryHalfPlane ∩ ball x r) ∧
      mfderivWithin 𝓘(ℝ, ℂ) vertexModel (v ∘ boundaryAffine upper 0 1)
          boundaryHalfPlane x I =
        potentialProductStructure (Fin 3) (v (boundaryAffine upper 0 1 x))
          (mfderivWithin 𝓘(ℝ, ℂ) vertexModel (v ∘ boundaryAffine upper 0 1)
            boundaryHalfPlane x (1 : ℂ)) := by
  let g := boundaryAffine upper 0 1
  let Ω := g ⁻¹' (Z : Set ℂ)ᶜ ∩ {z : ℂ | z.im < 1 / 2}
  have hg : ContDiff ℝ ∞ g := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + (1 : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + I - (1 : ℂ) * z)
      fun_prop
  have hΩ : IsOpen Ω :=
    (Z.finite_toSet.isClosed.isOpen_compl.preimage hg.continuous).inter
      (isOpen_lt continuous_im continuous_const)
  have hxΩ : x ∈ Ω := ⟨hx.2, by change x.im < 1 / 2; rw [hx₀]; norm_num⟩
  have hm : MapsTo g (boundaryHalfPlane ∩ Ω) (complexStrip \ (Z : Set ℂ)) := by
    intro z hz
    refine ⟨?_, hz.2.1⟩
    have h₀ : 0 ≤ z.im := hz.1
    have h₁ : z.im < 1 / 2 := hz.2.2
    cases upper
    · simpa [g, boundaryAffine, complexStrip] using
        And.intro h₀ (by linarith : z.im ≤ 1)
    · have hz' : 1 - z.im ∈ Icc (0 : ℝ) 1 := by constructor <;> linarith
      simpa [g, boundaryAffine, complexStrip] using hz'
  obtain ⟨r, hr, hsmooth, hjets⟩ := block_higher_edge u Z v hv hval hgrad upper x hx₀ hx
    (v (g x)) (mem_extChartAt_source _)
  obtain ⟨s, hs, hsΩ⟩ := Metric.isOpen_iff.1 hΩ x hxΩ
  let R := min r s
  have hR : 0 < R := lt_min hr hs
  have hRr : ball x R ⊆ ball x r := ball_subset_ball (min_le_left _ _)
  have hRΩ : ball x R ⊆ Ω := (ball_subset_ball (min_le_right _ _)).trans hsΩ
  refine ⟨R, hR, hsmooth.mono (inter_subset_inter_right _ hRr), ?_⟩
  have hxH : x ∈ boundaryHalfPlane := hx₀.ge
  have hyΩ : x ∈ boundaryHalfPlane ∩ Ω := ⟨hxH, hxΩ⟩
  have hyr : x ∈ boundaryHalfPlane ∩ ball x r := ⟨hxH, mem_ball_self hr⟩
  have hvalx := hval.tendsto_at (hm hyΩ)
  have hvmd : MDifferentiableWithinAt 𝓘(ℝ, ℂ) vertexModel (v ∘ g)
      boundaryHalfPlane x :=
    (mdifferentiableWithinAt_inter (isOpen_ball.mem_nhds hyr.2)).1
      (hsmooth.mdifferentiableOn (by simp) x hyr)
  have humd (n : ℕ) : MDifferentiableWithinAt 𝓘(ℝ, ℂ) vertexModel
      ((u n).complexMap ∘ g) boundaryHalfPlane x :=
    (mdifferentiableWithinAt_inter (hΩ.mem_nhds hyΩ.2)).1
      (((u n).complexMap_smooth.comp hg.contMDiff.contMDiffOn
        (fun _ hz ↦ (hm hz).1)).mdifferentiableOn (by simp) x hyΩ)
  have hSx := uniqueDiffOn_setOfPred_le_im 0 x hxH
  have hfirst := HigherConvergence.tendstoLocallyUniformlyOn_fderivWithin_of_first_jets
    (fun z (hz : z ∈ boundaryHalfPlane ∩ ball x r) ↦
      uniqueDiffOn_setOfPred_le_im 0 z hz.1) (hjets 1)
  apply block_within_cr_of_first_jets hSx humd hvmd hvalx (hfirst.tendsto_at hyr)
  intro n
  have h := (u n).complexMap_comp_equationWithin stripData_hamiltonian hyΩ
    (((uniqueDiffOn_setOfPred_le_im 0).inter hΩ) x hyΩ)
    (fun _ hz ↦ (hm hz).1) (hasDerivAt_boundaryAffine upper 0 1 x).differentiableAt
  rw [block_freezeSmooth] at h
  simpa only [mfderivWithin_inter (hΩ.mem_nhds hyΩ.2)] using h

/-- Native bounded-energy extraction gives the actual smooth equation in the
interior and at both closed edges off one finite set, with finite limiting area. -/
theorem exists_block_closedEdge_solution_subseq (t : ℝ)
    {input output : Chord t} (u : ℕ → NativeInterface.Strip input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → (Fin 3 → UnitSphere)),
      StrictMono σ ∧ ↑Z ⊆ complexStrip ∧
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
      IntegrableOn (boundaryAreaDensity (sphereProductForm (Fin 3)) v univ)
        ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∧
      (∫ z in {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z,
        boundaryAreaDensity (sphereProductForm (Fin 3)) v univ z) ≤ A ∧
      ∀ (upper : Bool) (x : ℂ), x.im = 0 →
        boundaryAffine upper 0 1 x ∈ complexStrip \ ↑Z →
        ∃ r > 0, ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞
          (v ∘ boundaryAffine upper 0 1) (boundaryHalfPlane ∩ ball x r) ∧
          mfderivWithin 𝓘(ℝ, ℂ) vertexModel (v ∘ boundaryAffine upper 0 1)
              boundaryHalfPlane x I =
            potentialProductStructure (Fin 3) (v (boundaryAffine upper 0 1 x))
              (mfderivWithin 𝓘(ℝ, ℂ) vertexModel (v ∘ boundaryAffine upper 0 1)
                boundaryHalfPlane x (1 : ℂ)) := by
  obtain ⟨_, _, hsub⟩ := exists_block_solution_concentration_subseq t
  obtain ⟨σ, Z, v, hσ, hZS, _, _, hv, hval, hl, hu, hs, hCR, hgrad⟩ := hsub u hA
  obtain ⟨hi, hb⟩ := block_limit_area_bound (fun n ↦ u (σ n)) Z v hv hval hgrad
    (fun n ↦ hA (σ n))
  exact ⟨σ, Z, v, hσ, hZS, hv, hval, hl, hu, hs, hCR, hi, hb,
    block_edge_solution (fun n ↦ u (σ n)) Z v hv hval hgrad⟩

end JainFirst.Native.Slice.Block
