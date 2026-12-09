module

public import JainFirst.Floer.PolygonCalculus
public import JainFirst.Floer.PolygonDataTransport
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! Pullbacks by a smooth family of actual maps and their source derivatives. -/

public noncomputable section

open Complex Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer

variable {A F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Joint smoothness of a partial source derivative, including its evaluation at a fixed vector. -/
theorem sourcePartialDerivative_contDiffAt {g : A × ℂ → F} {p : A × ℂ}
    (hg : ContDiffAt ℝ ∞ g p) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ fderiv ℝ (fun w ↦ g (q.1, w)) q.2 v) p := by
  let G : ((A × ℂ) × ℂ) → A × ℂ := fun q ↦ (q.1.1, q.2)
  have hG : ContDiff ℝ ∞ G := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  let g₀ : (A × ℂ) → ℂ → F := fun q w ↦ g (q.1, w)
  have h₀ : ContDiffAt ℝ ∞ g₀.uncurry (p, p.2) :=
    ContDiffAt.comp (p, p.2) (g := g) (f := G) hg hG.contDiffAt
  exact (ContDiffAt.fderiv (f := g₀) (g := Prod.snd) h₀ contDiffAt_snd
    (by simp)).clm_apply contDiffAt_const

/-- The source derivative computed on an actual closed-disc map equals the ordinary
derivative of any ambient-smooth formula for it on the punctured surface. -/
theorem discAutomorphism_fderivWithin_eq_formula {n : ℕ} {d : PolygonDomain n}
    (g : DiscAutomorphism) {f : ℂ → ℂ} (he : EqOn g.toFun f d.surface) {z : ℂ}
    (hz : z ∈ d.surface) (hf : DifferentiableAt ℝ f z) :
    fderivWithin ℝ g.toFun closedDisc z = fderiv ℝ f z := by
  have hd := d.uniqueDiffOn_surface z hz
  have hsub : d.surface ⊆ closedDisc := fun _ hz' ↦ hz'.1
  have hg := ((g.differentiableWithinAt_closedDisc hz.1).hasFDerivWithinAt.mono hsub).fderivWithin hd
  have hF := hf.hasFDerivAt.hasFDerivWithinAt.fderivWithin hd
  calc
    _ = fderivWithin ℝ g.toFun d.surface z := hg.symm
    _ = fderivWithin ℝ f d.surface z := fderivWithin_congr' he hz
    _ = _ := hF

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : PolygonDomain n}

/-- Pull back a fixed polygon one-form by a smooth family of source maps. -/
theorem polygonHamiltonian_pullbackFamily_smooth (D : PolygonData d form)
    {S : Set (A × ℂ)} {g : A × ℂ → ℂ}
    (hg : ∀ p ∈ S, ContDiffAt ℝ ∞ g p) (hD : MapsTo g S d.surface) (v : ℂ) :
    ContMDiffOn ((𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ D.hamiltonianForm (g (p.1, p.2.1)) p.2.2
        (fderiv ℝ (fun w ↦ g (p.1, w)) p.2.1 v)) {p | (p.1, p.2.1) ∈ S} := by
  let Q := (𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)
  let T : Set (A × ℂ × M) := {p | (p.1, p.2.1) ∈ S}
  let φ : (A × ℂ × M) → A × ℂ := fun p ↦ (p.1, p.2.1)
  let u : (A × ℂ × M) → ℂ × M := fun p ↦ (g (φ p), p.2.2)
  let w : (A × ℂ × M) → ℂ := fun p ↦ fderiv ℝ (fun z ↦ g (p.1, z)) p.2.1 v
  have hφ : ContMDiff Q 𝓘(ℝ, A × ℂ) ∞ φ :=
    contMDiff_fst.prodMk_space (contMDiff_fst.comp contMDiff_snd)
  have hM : ContMDiff Q I ∞ (fun p : A × ℂ × M ↦ p.2.2) := contMDiff_snd.comp contMDiff_snd
  have hu : ContMDiffOn Q (𝓘(ℝ, ℂ).prod I) ∞ u T := by
    intro p hp
    exact (((hg (φ p) hp).contMDiffAt.comp p hφ.contMDiffAt).prodMk hM.contMDiffAt).contMDiffWithinAt
  have hum : MapsTo u T (d.surface ×ˢ univ) := fun _ hp ↦ ⟨hD hp, mem_univ _⟩
  have hw : ContMDiffOn Q 𝓘(ℝ, ℂ) ∞ w T := by
    intro p hp
    exact (((sourcePartialDerivative_contDiffAt (hg (φ p) hp) v).contMDiffAt).comp p
      hφ.contMDiffAt).contMDiffWithinAt
  have hRe : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun z : ℂ ↦ z.re) := Complex.reCLM.contDiff.contMDiff
  have hIm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ (fun z : ℂ ↦ z.im) := Complex.imCLM.contDiff.contMDiff
  have hR : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p ↦ (w p).re) T := hRe.comp_contMDiffOn hw
  have hI : ContMDiffOn Q 𝓘(ℝ) ∞ (fun p ↦ (w p).im) T := hIm.comp_contMDiffOn hw
  apply ((hR.mul (D.smoothReal.comp hu hum)).add (hI.mul (D.smoothImag.comp hu hum))).congr
  intro p _
  rw [PolygonData.hamiltonianForm_apply]
  rfl

end JainFirst.Floer
