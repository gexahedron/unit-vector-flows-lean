module

public import JainFirst.Unconditional.DesignatedBrokenPairLimits.EquationFirstSourceJet
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.AutonomousGaugeClosed
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.Data

/-! The closedness of the genuine unary one-form is inherited by any
literal native equation limit on its smooth interior. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer UnaryStrip JainFirst.NativeInterface.V2 JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private theorem pulled_unary_oneForm_chart_diff
    (A : StripData form) (d : PolygonDomain 1) (r : SphereAutomorphism)
    {z : ℂ} (x : M) (v : ℂ)
    (hSurf : ∀ᶠ w : ℂ in 𝓝 z,r (w : OnePoint ℂ) ∈
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' d.surface) :
    DifferentiableAt ℝ (fun p : ℂ × E ↦
      NativeInterface.oneForm (UnaryStrip.polygonData A d) (affineRead r p.1)
        (fderiv ℝ (affineRead r) p.1 v) ((extChartAt I x).symm p.2))
      (z,extChartAt I x x) := by
  let χ := extChartAt I x
  let p : ℂ × E := (z,χ x)
  let τ := unaryTime d ∘ affineRead r
  have hτ : ContDiffAt ℝ ∞ τ z := (native_pulledTime_regular hSurf.self_of_nhds).2.1
  have hχx := χ.map_source (mem_extChartAt_source (I := I) x)
  have hχ := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hχx)
  have hTarget : ContMDiffAt 𝓘(ℝ,ℂ × E) I ∞ (fun q : ℂ × E ↦ χ.symm q.2) p :=
    hχ.comp p contDiffAt_snd.contMDiffAt
  have hT : ContDiffAt ℝ ∞ (τ ∘ Prod.fst : ℂ × E → ℝ) p :=
    hτ.comp p contDiffAt_fst
  have hHamilton := (A.hamiltonian.contMDiff.contMDiffAt.comp p
    (hT.contMDiffAt.prodMk hTarget)).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun q : ℂ × E ↦ fderiv ℝ τ q.1 v) p :=
    ((hτ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).comp p contDiffAt_fst
  have h := (hv.mul hHamilton).differentiableAt (by simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_fst.tendsto p).eventually hSurf] with q hq
  have he := (native_pulledTime_regular hq).2.2 v
  change NativeInterface.oneForm (UnaryStrip.polygonData A d) (affineRead r q.1)
      (fderiv ℝ (affineRead r) q.1 v) (χ.symm q.2) =
    fderiv ℝ τ q.1 v * A.hamiltonian (τ q.1,χ.symm q.2)
  unfold NativeInterface.oneForm
  rw [UnaryStrip.polygonData_oneForm,he]; rfl

private theorem original_polygon_oneForm_chart_diff {n : ℕ} {d : PolygonDomain n}
    (P : PolygonData d form) {z : ℂ} (hz : d.surface ∈ 𝓝 z) (x : M) (v : ℂ) :
    DifferentiableAt ℝ (fun q : ℂ × E ↦ NativeInterface.oneForm P q.1 v
      ((extChartAt I x).symm q.2)) (z,extChartAt I x x) := by
  let χ := extChartAt I x
  let q : ℂ × E := (z,χ x)
  have hχx := χ.map_source (mem_extChartAt_source (I := I) x)
  have hχ := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
    ((isOpen_extChartAt_target x).mem_nhds hχx)
  have hX : ContMDiffAt 𝓘(ℝ,ℂ × E) I ∞ (fun p : ℂ × E ↦ χ.symm p.2) q :=
    hχ.comp q contDiffAt_snd.contMDiffAt
  let R (p : ℂ × E) : ℂ × M := (p.1,χ.symm p.2)
  have hRead : ContMDiffAt 𝓘(ℝ,ℂ × E) (𝓘(ℝ,ℂ).prod I) ∞ R q :=
    contDiffAt_fst.contMDiffAt.prodMk hX
  have hSurface : d.surface ×ˢ (univ : Set M) ∈ 𝓝 (R q) := by
    change _ ∈ 𝓝 (z,χ.symm (χ x))
    exact prod_mem_nhds hz univ_mem
  have hRe := ((P.smoothReal.contMDiffAt hSurface).comp q hRead).contDiffAt
  have hIm := ((P.smoothImag.contMDiffAt hSurface).comp q hRead).contDiffAt
  unfold NativeInterface.oneForm
  exact ((contDiffAt_const.mul hRe).add (contDiffAt_const.mul hIm)).differentiableAt (by simp)

/-- In a genuine interior window the first native equation jet cannot
converge from closed unary equations to a non-closed target equation. -/
theorem native_curl_zero_of_autonomous_unary_equation_limit
    (A : StripData form) (dseq : ℕ → PolygonDomain 1) {n : ℕ} {d : PolygonDomain n}
    (P : PolygonData d form) {r : ℕ → SphereAutomorphism} {locus : Set ℂ}
    (h : EquationConverges (fun m ↦ NativeInterface.oneForm (UnaryStrip.polygonData A (dseq m)))
      (fun m w x ↦ ((UnaryStrip.polygonData A (dseq m)).complexStructure w).toEndomorphism x)
      (NativeInterface.oneForm P) (fun w x ↦ (P.complexStructure w).toEndomorphism x) r locus)
    {z : ℂ} (hL : locus ∈ 𝓝 z) (hD : d.surface ∈ 𝓝 z) (x : M) {c : ℝ}
    (hH : ∀ t,A.hamiltonian (t,x) = c)
    (hMaps : ∀ᶠ m in atTop,∀ᶠ w : ℂ in 𝓝 z,r m (w : OnePoint ℂ) ∈
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' (dseq m).surface) :
    fderiv ℝ (fun w ↦ NativeInterface.oneForm P w Complex.I x) z 1 =
      fderiv ℝ (fun w ↦ NativeInterface.oneForm P w 1 x) z Complex.I := by
  have hI := native_equation_first_source_derivative h hL x (v := Complex.I) (by simp) 1
    (hMaps.mono fun m hm ↦ pulled_unary_oneForm_chart_diff A (dseq m) (r m) x Complex.I hm)
    (original_polygon_oneForm_chart_diff P hD x Complex.I)
  have h1 := native_equation_first_source_derivative h hL x (v := 1) (by simp) Complex.I
    (hMaps.mono fun m hm ↦ pulled_unary_oneForm_chart_diff A (dseq m) (r m) x 1 hm)
    (original_polygon_oneForm_chart_diff P hD x 1)
  exact tendsto_nhds_unique hI
    (h1.congr' (hMaps.mono fun m hm ↦ (autonomous_unary_gauge_closed A (dseq m) (r m) x hH hm).symm))

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_curl_zero_of_autonomous_unary_equation_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_curl_zero_of_autonomous_unary_equation_limit
