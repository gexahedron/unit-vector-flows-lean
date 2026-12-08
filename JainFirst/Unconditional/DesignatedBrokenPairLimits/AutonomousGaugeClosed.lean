module

public import JainFirst.Unconditional.Extraction.LevelChartConvergence
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.NativeInterface.Data
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Closedness of the physically pulled-back unary equations at fixed
target value. The gauge is arbitrary and the marked source is literal. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

open Floer UnaryStrip JainFirst.Unconditional.Extraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Actual pullback of unary time, smooth wherever a physical gauge is
finite and lands in the original punctured domain. -/
theorem native_pulledTime_regular {d : PolygonDomain 1} {r : SphereAutomorphism} {z : ℂ}
    (hz : r (z : OnePoint ℂ) ∈ (fun w : ℂ ↦ (w : OnePoint ℂ)) '' d.surface) :
    affineRead r z ∈ d.surface ∧
      ContDiffAt ℝ ∞ (unaryTime d ∘ affineRead r) z ∧
    ∀ v : ℂ,fderiv ℝ (unaryTime d) (affineRead r z) (fderiv ℝ (affineRead r) z v) =
      fderiv ℝ (unaryTime d ∘ affineRead r) z v := by
  obtain ⟨w,hw,hwz⟩ := hz
  have hread : affineRead r z = w := by
    unfold affineRead
    rw [← hwz]
    rfl
  have hne : r (z : OnePoint ℂ) ≠ OnePoint.infty := by
    rw [← hwz]
    exact OnePoint.coe_ne_infty w
  have hφ := contDiffAt_affineRead r hne
  have ht : ContDiffAt ℝ ∞ (unaryTime d) (affineRead r z) := by
    rw [hread]
    exact unaryTime_contDiffAt d hw
  have hmem : affineRead r z ∈ d.surface := by rw [hread]; exact hw
  refine ⟨hmem,ht.comp z hφ,fun v ↦ ?_⟩
  exact congrArg (fun T : ℂ →L[ℝ] ℝ ↦ T v)
    (fderiv_comp z (ht.differentiableAt (by simp)) (hφ.differentiableAt (by simp))).symm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Pullbacks of the actual autonomous unary Hamiltonian form have zero
source curl on every window mapped to the original punctured source. -/
theorem autonomous_unary_gauge_closed
    (A : StripData form) (d : PolygonDomain 1) (r : SphereAutomorphism)
    {z : ℂ} (x : M) {c : ℝ} (hA : ∀ t,A.hamiltonian (t,x) = c)
    (hSurf : ∀ᶠ q : ℂ in 𝓝 z,r (q : OnePoint ℂ) ∈
      (fun w : ℂ ↦ (w : OnePoint ℂ)) '' d.surface) :
    let K := fun q v ↦ NativeInterface.oneForm (UnaryStrip.polygonData A d)
      (affineRead r q) (fderiv ℝ (affineRead r) q v) x
    fderiv ℝ (fun q ↦ K q Complex.I) z 1 = fderiv ℝ (fun q ↦ K q 1) z Complex.I := by
  let K := fun q v ↦ NativeInterface.oneForm (UnaryStrip.polygonData A d)
    (affineRead r q) (fderiv ℝ (affineRead r) q v) x
  let τ := unaryTime d ∘ affineRead r
  change fderiv ℝ (fun q ↦ K q Complex.I) z 1 = fderiv ℝ (fun q ↦ K q 1) z Complex.I
  have hτ : ContDiffAt ℝ ∞ τ z := (native_pulledTime_regular hSurf.self_of_nhds).2.1
  have he (v : ℂ) : (fun q ↦ K q v) =ᶠ[𝓝 z] fun q ↦ fderiv ℝ τ q v * c := by
    filter_upwards [hSurf] with q hq
    have hr := (native_pulledTime_regular hq).2.2 v
    change NativeInterface.oneForm (UnaryStrip.polygonData A d)
      (affineRead r q) (fderiv ℝ (affineRead r) q v) x = _
    unfold NativeInterface.oneForm
    rw [UnaryStrip.polygonData_oneForm,hA,hr]
  have hd (v : ℂ) : HasFDerivAt (fun q ↦ fderiv ℝ τ q v)
      ((fderiv ℝ (fderiv ℝ τ) z).flip v) z := by
    have hs := ((hτ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
    simpa only [ContinuousLinearMap.comp_zero,zero_add] using hs.clm_apply (hasFDerivAt_const v z)
  have hK (v : ℂ) : fderiv ℝ (fun q ↦ K q v) z =
      c • ((fderiv ℝ (fderiv ℝ τ) z).flip v) := by
    rw [(he v).fderiv_eq,fderiv_mul_const ((hd v).differentiableAt),(hd v).fderiv]
  rw [hK,hK]
  simp only [smul_apply,ContinuousLinearMap.flip_apply]
  exact congrArg (fun a : ℝ ↦ c • a) ((hτ.isSymmSndFDerivAt (by simp)) 1 Complex.I)

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.native_pulledTime_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.native_pulledTime_regular

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.autonomous_unary_gauge_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.autonomous_unary_gauge_closed
