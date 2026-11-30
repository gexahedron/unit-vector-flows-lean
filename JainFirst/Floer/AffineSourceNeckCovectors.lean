module

public import JainFirst.Floer.CalibratedBlockHamiltonians
import all JainFirst.Floer.CalibratedBlockHamiltonians
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.Floer.StableStripEdges
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.Cards.ClassInvariant3Log

/-! Actual angular one-forms in arbitrary signed smooth affine source coordinates. -/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer Floer.CayleyEnds Floer.StableStrip

set_option backward.isDefEq.respectTransparency false

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Time in a signed source model is defined by its true rotated strip logarithm. -/
def affineSourceTime (F : A × ℂ → ℂ) (c : A → ℝ) (p : A × ℂ) : ℝ :=
  (stripLog (F p - (c p.1 : ℂ))).im

theorem affineSourceTime_contDiffAt_of_slitPlane {F : A × ℂ → ℂ} {c : A → ℝ} {p : A × ℂ}
    (hF : ContDiffAt ℝ ∞ F p) (hc : ContDiffAt ℝ ∞ c p.1)
    (hBranch : -Complex.I * (F p - (c p.1 : ℂ)) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (affineSourceTime F c) p := by
  let W (q : A × ℂ) := F q - (c q.1 : ℂ)
  have hW : ContDiffAt ℝ ∞ W p := hF.sub (Complex.ofRealCLM.contDiff.contDiffAt.comp p
    (hc.comp p (f := Prod.fst) contDiffAt_fst))
  have ht := (analyticAt_clog hBranch |>.restrictScalars (𝕜 := ℝ)).contDiffAt.comp
    p (contDiffAt_const.mul hW : ContDiffAt ℝ ∞ (fun q ↦ -Complex.I * W q) p)
  have hLog : ContDiffAt ℝ ∞ (fun q ↦ stripLog (W q)) p :=
    (UnaryStrip.contDiffAt_complex_div ht.neg contDiffAt_const (ofReal_ne_zero.mpr Real.pi_ne_zero)).add
      contDiffAt_const
  exact Complex.imCLM.contDiff.contDiffAt.comp p hLog

theorem affineSourceTime_contDiffAt {F : A × ℂ → ℂ} {c : A → ℝ} {p : A × ℂ}
    (hF : ContDiffAt ℝ ∞ F p) (hc : ContDiffAt ℝ ∞ c p.1)
    (hI : 0 ≤ (F p).im) (hNe : F p ≠ (c p.1 : ℂ)) :
    ContDiffAt ℝ ∞ (affineSourceTime F c) p :=
  affineSourceTime_contDiffAt_of_slitPlane hF hc (rotated_mem_slitPlane
    (by simpa only [sub_im,ofReal_im,sub_zero] using hI) (sub_ne_zero.mpr hNe))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

def affineSourceCovector (D : StripData form) (F : A × ℂ → ℂ) (c : A → ℝ) (p : A × ℂ) (x : M) :
    ℂ →L[ℝ] ℝ :=
  D.hamiltonian (affineSourceTime F c p,x) • fderiv ℝ (fun z ↦ affineSourceTime F c (p.1,z)) p.2

theorem affineSourceCovector_contMDiffAt_of_slitPlane (D : StripData form) {F : A × ℂ → ℂ}
    {c : A → ℝ} {p : A × ℂ} (hF : ContDiffAt ℝ ∞ F p) (hc : ContDiffAt ℝ ∞ c p.1)
    (hBranch : -Complex.I * (F p - (c p.1 : ℂ)) ∈ Complex.slitPlane) (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ,A × ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : (A × ℂ) × M ↦ affineSourceCovector D F c q.1 q.2 v) (p,x) := by
  have ht := affineSourceTime_contDiffAt_of_slitPlane hF hc hBranch
  have hTime := ht.contMDiffAt.comp (p,x) (contMDiffAt_fst (I := 𝓘(ℝ,A × ℂ)) (J := I))
  have hRead := hTime.prodMk (contMDiffAt_snd (I := 𝓘(ℝ,A × ℂ)) (J := I))
  have hHam := D.hamiltonian.contMDiff.contMDiffAt.comp (p,x) hRead
  have hDt := (sourcePartialDerivative_contDiffAt ht v).contMDiffAt.comp (p,x)
    (contMDiffAt_fst (I := 𝓘(ℝ,A × ℂ)) (J := I))
  exact (hHam.mul hDt).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

theorem affineSourceCovector_contMDiffAt (D : StripData form) {F : A × ℂ → ℂ}
    {c : A → ℝ} {p : A × ℂ} (hF : ContDiffAt ℝ ∞ F p) (hc : ContDiffAt ℝ ∞ c p.1)
    (hI : 0 ≤ (F p).im) (hNe : F p ≠ (c p.1 : ℂ)) (x : M) (v : ℂ) :
    ContMDiffAt (𝓘(ℝ,A × ℂ).prod I) 𝓘(ℝ) ∞
      (fun q : (A × ℂ) × M ↦ affineSourceCovector D F c q.1 q.2 v) (p,x) :=
  affineSourceCovector_contMDiffAt_of_slitPlane D hF hc (rotated_mem_slitPlane
    (by simpa only [sub_im,ofReal_im,sub_zero] using hI) (sub_ne_zero.mpr hNe)) x v

variable {m n : ℕ}

/-- An exact affine frame change preserves the transverse time. -/
theorem affineNeckTime_eq_stripLog_of_posAffine (p : PolygonDomain n) (i : Fin n) (z w : ℂ)
    {a b c : ℝ} (ha : 0 < a)
    (hW : outputHalfPlaneCoordinate p z = (a : ℂ) * w + (b : ℂ))
    (hc : finiteCoordinate p i = a*c+b) :
    affineNeckTime p i z = (stripLog (w - (c : ℂ))).im := by
  rw [affineNeckTime_coordinate,hW,hc]
  have h : (a : ℂ) * w + (b : ℂ) - ((a*c+b : ℝ) : ℂ) = (a : ℂ) * (w - (c : ℂ)) := by
    push_cast
    ring
  rw [h,stripLog_im_pos_mul _ ha]

/-- Identify a pulled neck coefficient by a locally differentiable time formula
in the original chart, including either straight closed boundary side. -/
theorem affineNeckCovector_pullback_of_sourceTime (D : StripData form)
    (d : PolygonDomain m) (p : PolygonDomain n) (i : Fin n) (g : DiscAutomorphism) {t : ℂ → ℝ}
    {z : ℂ} (hz : z ∈ d.surface) (hp : g.toFun z ∈ p.surface)
    (hT : (affineNeckTime p i ∘ g.toFun) =ᶠ[𝓝[d.surface] z] t) (ht : DifferentiableAt ℝ t z)
    (x : M) :
    (affineNeckCovector D.hamiltonian p i (g.toFun z) x).comp (fderivWithin ℝ g.toFun closedDisc z) =
      D.hamiltonian (t z,x) • fderiv ℝ t z := by
  have hOld : ContDiffAt ℝ ∞ (affineNeckTime p i) (g.toFun z) :=
    affineNeckTime_contDiffAt_comp (d := fun _ : ℂ ↦ p) (z := id) contDiffAt_const contDiffAt_id hp i
  have hg := (g.differentiableWithinAt_closedDisc hz.1).hasFDerivWithinAt.mono
    (show d.surface ⊆ closedDisc from fun _ w ↦ w.1)
  have hComp := (hOld.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt z hg
  have hf := hT.fderivWithin_eq_of_mem (𝕜 := ℝ) hz
  rw [hComp.fderivWithin (d.uniqueDiffOn_surface z hz),
    ht.hasFDerivAt.hasFDerivWithinAt.fderivWithin (d.uniqueDiffOn_surface z hz)] at hf
  ext v
  have hEval := congrArg (fun K : ℂ →L[ℝ] ℝ ↦ K v) hf
  change fderiv ℝ (affineNeckTime p i) (g.toFun z) (fderivWithin ℝ g.toFun closedDisc z v) =
    fderiv ℝ t z v at hEval
  have hTz : affineNeckTime p i (g.toFun z) = t z := hT.self_of_nhdsWithin hz
  simp only [ContinuousLinearMap.comp_apply,affineNeckCovector,smul_apply,hTz,hEval]

end JainFirst.NativeInterface.V2.MarkedAffineSplice
