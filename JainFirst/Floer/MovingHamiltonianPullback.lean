module

public import JainFirst.Floer.PolygonFamilyDifferentials
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Pullbacks of actual parameter-dependent Hamiltonian covectors. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {A E H M : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]

/-- The smooth pullback construction also permits the covector field itself
to vary with the same actual marked-body parameter. -/
theorem hamiltonianForm_movingPullback_smooth (F : A → ℂ → M → ℂ →L[ℝ] ℝ)
    {S D : Set (A × ℂ)} {g : A × ℂ → ℂ}
    (hF : ∀ v : ℂ, ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ F p.1 p.2.1 p.2.2 v) {p | (p.1,p.2.1) ∈ D})
    (hg : ∀ p ∈ S, ContDiffAt ℝ ∞ g p) (hMap : MapsTo (fun p ↦ (p.1,g p)) S D) (w : ℂ) :
    ContMDiffOn (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ F p.1 (g (p.1,p.2.1)) p.2.2
        (fderiv ℝ (fun y ↦ g (p.1,y)) p.2.1 w)) {p | (p.1,p.2.1) ∈ S} := by
  let Q := 𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)
  let T : Set (A × ℂ × M) := {p | (p.1,p.2.1) ∈ S}
  let D' : Set (A × ℂ × M) := {p | (p.1,p.2.1) ∈ D}
  let φ (p : A × ℂ × M) := (p.1,p.2.1)
  let u (p : A × ℂ × M) := (p.1,g (φ p),p.2.2)
  let v (p : A × ℂ × M) := fderiv ℝ (fun y ↦ g (p.1,y)) p.2.1 w
  have hφ : ContMDiff Q 𝓘(ℝ,A × ℂ) ∞ φ := contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hM : ContMDiff Q I ∞ (fun p : A × ℂ × M ↦ p.2.2) := contMDiff_snd.comp contMDiff_snd
  have hZ : ContMDiffOn Q 𝓘(ℝ,ℂ) ∞ (fun p : A × ℂ × M ↦ g (φ p)) T := by
    intro p hp
    exact ((hg (φ p) hp).contMDiffAt.comp p hφ.contMDiffAt).contMDiffWithinAt
  have hu : ContMDiffOn Q Q ∞ u T :=
    contMDiffOn_fst.prodMk (hZ.prodMk hM.contMDiffOn)
  have hU : MapsTo u T D' := fun _ hp ↦ hMap hp
  have hv : ContMDiffOn Q 𝓘(ℝ,ℂ) ∞ v T := by
    intro p hp
    exact ((sourcePartialDerivative_contDiffAt (hg (φ p) hp) w).contMDiffAt.comp p
      hφ.contMDiffAt).contMDiffWithinAt
  have hRe : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ (fun z : ℂ ↦ z.re) := reCLM.contDiff.contMDiff
  have hIm : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ) ∞ (fun z : ℂ ↦ z.im) := imCLM.contDiff.contMDiff
  have hR : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p ↦ (v p).re) T := hRe.comp_contMDiffOn hv
  have hI : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p ↦ (v p).im) T := hIm.comp_contMDiffOn hv
  refine ((hR.mul ((hF 1).comp hu hU)).add (hI.mul ((hF Complex.I).comp hu hU))).congr ?_
  intro p _
  let K := F p.1 (g (φ p)) p.2.2
  have hV : (v p).re • (1 : ℂ) + (v p).im • Complex.I = v p := by
    apply Complex.ext <;> simp [Complex.real_smul]
  change K (v p) = (v p).re * K 1 + (v p).im * K Complex.I
  calc
    K (v p) = K ((v p).re • (1 : ℂ) + (v p).im • Complex.I) := congrArg K hV.symm
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

end JainFirst.Floer
