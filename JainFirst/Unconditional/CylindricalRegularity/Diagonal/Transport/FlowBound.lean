module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.Generic
public import JainFirst.Floer.GraphDiscEndpointTransportAmbient
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Package T: the flow-derivative bound for every datum on a sphere product (agent `dtt`)

Plan: `research/agents/cyl_end_data/diagonal/survey/PLAN.md` (§3 step 9, the risk "uniform model-norm bounds on the
derivative of the gauge"). The frozen statement `EndFrameTransport` quantifies over an ARBITRARY strip datum `P` on
`Dart E → S²`, so the norm hypothesis `ChordFrameNormBound P _ K` of the generic final-frame transport
(`ImageEnd/Transport/Generic.lean`) cannot be taken from the height Hamiltonian (`chordFrameNormBound_one_of_height`).
It holds for every `P` by compactness:

* `exists_family_derivative_bound`: a jointly smooth family `g t` of self-maps of `ι → S²` has derivatives bounded
  uniformly for `t ∈ [0, 1]` in the model norms (the proof of `exists_graphDiscEndpointTransportDerivative_bound`,
  `Floer/GraphDiscEndpointTransportBounds.lean`, with the time parameter added: the radial ambient extension is
  jointly smooth on `ℝ × Ω`, its derivative is continuous on the compact `[0, 1] × S^ι`, and the coordinatewise
  inclusion reads the model norm exactly);
* `chordFrameNormBound_of_sphereProduct`: applied to `t ↦ chordFlow P 1 t` and to its inverses `t ↦ chordFlow P t 1`.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι]

local notation "Mι" => (ι → UnitSphere)
local notation "Aι" => (ι → Vec3)
local notation "Iι" => sphereProductModel ι
local notation "Fι" => (ι → EuclideanSpace ℝ (Fin 2))
local notation "inc" => graphDiscEndpointTransportInclusion ι

/-- **Uniform derivative bound for a jointly smooth family.** For a family `g t` of self-maps of the sphere product,
jointly smooth in the time and the point, one constant bounds every differential `d(g t)`, `t ∈ [0, 1]`, in the model
norms of the tangent spaces. -/
theorem exists_family_derivative_bound (g : ℝ → Mι → Mι)
    (hg : ContMDiff (𝓘(ℝ).prod Iι) Iι ∞ (uncurry g)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : Mι) (v : TangentSpace Iι x),
      ‖tangentSpaceCastModel Iι (g t x) (mfderiv Iι Iι (g t) x v)‖ ≤
        C * ‖tangentSpaceCastModel Iι x v‖ := by
  let Ω := graphDiscEndpointTransportAmbientOpen ι
  let R := graphDiscEndpointTransportNormalize ι
  let F : ℝ × Aι → Aι := fun q ↦ inc (g q.1 (R q.2))
  have hι := contMDiff_graphDiscEndpointTransportInclusion ι
  have hΩ : IsOpen (univ ×ˢ Ω : Set (ℝ × Aι)) :=
    isOpen_univ.prod (isOpen_graphDiscEndpointTransportAmbientOpen ι)
  have hpair : ContMDiffOn 𝓘(ℝ, ℝ × Aι) (𝓘(ℝ).prod Iι) ∞
      (fun q : ℝ × Aι ↦ (q.1, R q.2)) (univ ×ˢ Ω) := by
    refine ContMDiffOn.prodMk (contDiff_fst.contMDiff.contMDiffOn) ?_
    exact (contMDiffOn_graphDiscEndpointTransportNormalize ι).comp
      contDiff_snd.contMDiff.contMDiffOn (fun q hq ↦ hq.2)
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ω) :=
    (hι.comp_contMDiffOn (hg.comp_contMDiffOn hpair)).contDiffOn
  let K : Set (ℝ × Aι) := Icc (0 : ℝ) 1 ×ˢ range inc
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_range hι.continuous)
  have hKΩ : K ⊆ univ ×ˢ Ω := by
    rintro q ⟨-, ⟨x, hx⟩⟩
    refine ⟨mem_univ _, ?_⟩
    rw [← hx]
    exact graphDiscEndpointTransportInclusion_mem ι x
  have hD := (hF.continuousOn_fderiv_of_isOpen hΩ (by simp)).mono hKΩ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hD
  let B : ℝ := max 1 C
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B, hB, fun t ht x v ↦ ?_⟩
  have hx : (t, inc x) ∈ univ ×ˢ Ω := ⟨mem_univ _, graphDiscEndpointTransportInclusion_mem ι x⟩
  have hDiffF : DifferentiableAt ℝ F (t, inc x) :=
    ((hF (t, inc x) hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  let D : Aι →L[ℝ] Aι := (fderiv ℝ F (t, inc x)).comp (ContinuousLinearMap.inr ℝ ℝ Aι)
  have hft : HasFDerivAt (fun y : Aι ↦ F (t, y)) D (inc x) :=
    hDiffF.hasFDerivAt.comp (inc x) (hasFDerivAt_prodMk_right t (inc x))
  have he : (fun y : Aι ↦ F (t, y)) ∘ inc = inc ∘ g t := by
    funext y
    exact congrArg (fun z ↦ inc (g t z)) (graphDiscEndpointTransportNormalize_inclusion ι y)
  have hgt : MDifferentiableAt Iι Iι (g t) x :=
    ((hg.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)) x).mdifferentiableAt (by simp)
  have hd₁ := mfderiv_comp_apply x hft.differentiableAt.mdifferentiableAt
    ((hι x).mdifferentiableAt (by simp)) v
  rw [he, mfderiv_eq_fderiv, hft.fderiv] at hd₁
  have hd₂ := mfderiv_comp_apply x ((hι (g t x)).mdifferentiableAt (by simp)) hgt v
  have hd : D (mvfderiv Iι inc x v) = mvfderiv Iι inc (g t x) (mfderiv Iι Iι (g t) x v) :=
    hd₁.symm.trans hd₂
  rw [← norm_mvfderiv_graphDiscEndpointTransportInclusion ι (g t x),
    ← norm_mvfderiv_graphDiscEndpointTransportInclusion ι x, ← hd]
  have hDnorm : ‖D‖ ≤ B := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hinr : ‖ContinuousLinearMap.inr ℝ ℝ Aι‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
      simp
    calc ‖fderiv ℝ F (t, inc x)‖ * ‖ContinuousLinearMap.inr ℝ ℝ Aι‖
        ≤ ‖fderiv ℝ F (t, inc x)‖ * 1 :=
          mul_le_mul_of_nonneg_left hinr (norm_nonneg _)
      _ = ‖fderiv ℝ F (t, inc x)‖ := mul_one _
      _ ≤ C := hC (t, inc x) ⟨ht, x, rfl⟩
      _ ≤ B := le_max_right _ _
  exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_right hDnorm (norm_nonneg _))

/-- **The norm hypothesis of the final-frame transport, for every datum on a sphere product.** -/
theorem chordFrameNormBound_of_sphereProduct (P : StripData (sphereProductForm ι)) :
    ∃ K : ℝ, 0 < K ∧ ChordFrameNormBound P (sphereProductForm_isSymplectic ι) K := by
  have hn := (sphereProductForm_isSymplectic ι).isNondegenerate
  obtain ⟨C₁, hC₁, h₁⟩ := exists_family_derivative_bound (fun t ↦ chordFlow P 1 t)
    (contMDiff_chordFlow_fromOne P hn)
  obtain ⟨C₂, -, h₂⟩ := exists_family_derivative_bound (fun t ↦ chordFlow P t 1)
    (contMDiff_chordFlow_toOne P hn)
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), fun t ht z v ↦ ?_⟩
  let T := chordFinalFrameTransport P hn z t
  have hT : ‖tangentSpaceCastModel Iι (chordFlow P 1 t z) (T v)‖ =
      ‖tangentSpaceCastModel Iι (chordFlow P 1 t z) (mfderiv Iι Iι (chordFlow P 1 t) z v)‖ :=
    congrArg (fun a : TangentSpace Iι (chordFlow P 1 t z) ↦
      ‖tangentSpaceCastModel Iι (chordFlow P 1 t z) a‖) (chordFinalFrameTransport_apply P hn z t v)
  have hinv : (show Fι from v) =
      (show Fι from mfderiv Iι Iι (chordFlow P t 1) (chordFlow P 1 t z) (T v)) :=
    (T.symm_apply_apply v).symm.trans (chordFinalFrameTransport_symm_apply P hn z t (T v))
  constructor
  · rw [hT]
    exact (h₁ t ht z v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · have h := h₂ t ht (chordFlow P 1 t z) (T v)
    have hv : ‖tangentSpaceCastModel Iι z v‖ =
        ‖tangentSpaceCastModel Iι (chordFlow P t 1 (chordFlow P 1 t z))
          (mfderiv Iι Iι (chordFlow P t 1) (chordFlow P 1 t z) (T v))‖ :=
      congrArg (fun a : Fι ↦ ‖a‖) hinv
    rw [hv]
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport
