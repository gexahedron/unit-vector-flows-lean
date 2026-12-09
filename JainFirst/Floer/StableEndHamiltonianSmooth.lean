module

public import JainFirst.Floer.StableEndHamiltonians
import all JainFirst.Floer.StableEndHamiltonians
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripSmooth
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
The chosen cutoffs and the finite sum of end one-forms vary smoothly in the
angles whenever the common radial scale does. In particular the derivative
of the inverse time coordinate is smooth jointly with the angles.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer.StableEndHamiltonians

open UnaryStrip

set_option maxHeartbeats 800000 in
private theorem partialFDeriv_contDiffAt {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : A → ℂ → ℝ} {p : A × ℂ} (hf : ContDiffAt ℝ ∞ f.uncurry p) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ fderiv ℝ (f q.1) q.2 v) p := by
  let g : ((A × ℂ) × ℂ) → A × ℂ := fun q ↦ (q.1.1, q.2)
  have h₁ : ContDiff ℝ ∞ (Prod.fst : A × ℂ → A) := contDiff_fst
  have h₂ : ContDiff ℝ ∞ (Prod.fst : (A × ℂ) × ℂ → A × ℂ) := contDiff_fst
  have h₃ : ContDiff ℝ ∞ (Prod.snd : (A × ℂ) × ℂ → ℂ) := contDiff_snd
  have hg : ContDiffAt ℝ ∞ g (p, p.2) := ((h₁.comp h₂).prodMk h₃).contDiffAt
  have hc : ContDiffAt ℝ ∞ (f.uncurry ∘ g) (p, p.2) :=
    ContDiffAt.comp (p, p.2) (g := f.uncurry) (f := g) hf hg
  let F : (A × ℂ) → ℂ → ℝ := fun q ↦ f q.1
  have hF : ContDiffAt ℝ ∞ F.uncurry (p, p.2) := hc
  have hdt : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ fderiv ℝ (F q) q.2) p :=
    ContDiffAt.fderiv (f := F) (g := Prod.snd) hF contDiffAt_snd (by simp)
  exact hdt.clm_apply contDiffAt_const

private theorem endTime_family_contDiffAt {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {n : ℕ} (d : A → PolygonDomain n) (i : Fin (n + 1)) {p : A × ℂ}
    (hc : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ (d q.1).puncture i) p)
    (hz : p.2 ∈ (d p.1).surface) (hr : dist p.2 ((d p.1).puncture i) < 2) :
    ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ endTime (d q.1) i q.2) p := by
  let g : A × ℂ → ℂ := fun q ↦ q.2 / (-(d q.1).puncture i)
  have hg : ContDiffAt ℝ ∞ g p := contDiffAt_complex_div contDiffAt_snd hc.neg
    (neg_ne_zero.mpr (puncture_ne_zero (d p.1) i))
  have hmem : g p ∈ canonicalDomain.surface := by
    change p.2 / (-(d p.1).puncture i) ∈ canonicalDomain.surface
    rw [← rotation_apply]
    exact rotation_mem_surface (d p.1) i hz hr
  have hu : ContDiffAt ℝ ∞ (unaryTime canonicalDomain ∘ g) p :=
    ContDiffAt.comp p (unaryTime_contDiffAt canonicalDomain hmem) hg
  by_cases hi : i = 0
  · refine ((contDiffAt_const (c := (1 : ℝ))).sub hu).congr_of_eventuallyEq (Eventually.of_forall ?_)
    intro q
    simp [endTime, hi, rotation_apply, g]
  · refine hu.congr_of_eventuallyEq (Eventually.of_forall ?_)
    intro q
    simp [endTime, hi, rotation_apply, g]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n m : ℕ}

private theorem endCovector_family_smooth {d : (Fin m → ℝ) → PolygonDomain n}
    (C : ∀ a, RadialEnds (d a)) (P : Fin (n + 1) → StripData form)
    {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U)
    (hr : ContDiffOn ℝ ∞ (fun a ↦ (C a).radius) U) (i : Fin (n + 1)) (v : ℂ) :
    let S : Set ((Fin m → ℝ) × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ endCovector (d := d p.1) P (C p.1).radius i p.2.1 p.2.2 v) S := by
  let A := Fin m → ℝ
  let CmplxProduct := (𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)
  let proj : (A × ℂ × M) → A × ℂ := fun q ↦ (q.1, q.2.1)
  dsimp only
  intro p hp
  have hproj : ContMDiffAt CmplxProduct 𝓘(ℝ, A × ℂ) ∞ proj p :=
    contMDiffAt_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).contMDiffAt)
  have hM : ContMDiffAt CmplxProduct I ∞ (fun q : A × ℂ × M ↦ q.2.2) p :=
    (contMDiff_snd.comp contMDiff_snd).contMDiffAt
  have hc₀ : ContDiffAt ℝ ∞ (fun a : A ↦ (d a).puncture i) p.1 :=
    (contDiffOn_puncture hd i).contDiffAt (hU.mem_nhds hp.1)
  have hc : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ (d q.1).puncture i) (proj p) :=
    ContDiffAt.comp (proj p) (g := fun a : A ↦ (d a).puncture i) (f := Prod.fst) hc₀ contDiffAt_fst
  have hscale₀ : ContDiffAt ℝ ∞ (fun a : A ↦ (C a).radius) p.1 :=
    hr.contDiffAt (hU.mem_nhds hp.1)
  have hscale : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ (C q.1).radius) (proj p) :=
    ContDiffAt.comp (proj p) (g := fun a : A ↦ (C a).radius) (f := Prod.fst) hscale₀ contDiffAt_fst
  by_cases hnear : dist p.2.1 ((d p.1).puncture i) ≤ 3 * (C p.1).radius
  · have ht : ContDiffAt ℝ ∞ (fun q : A × ℂ ↦ endTime (d q.1) i q.2) (proj p) :=
      endTime_family_contDiffAt d i hc hp.2 (hnear.trans_lt (C p.1).radius_lt)
    have htime : ContMDiffAt CmplxProduct 𝓘(ℝ) ∞
        (fun q : A × ℂ × M ↦ endTime (d q.1) i q.2.1) p := ht.contMDiffAt.comp p hproj
    have hH := (P i).hamiltonian.contMDiff.contMDiffAt.comp p (htime.prodMk hM)
    have hB₀ : ContDiffAt ℝ ∞
        (fun q : A × ℂ ↦ endBump ((d q.1).puncture i) (C q.1).radius q.2) (proj p) :=
      baseBump.contDiff.contDiffAt.comp (proj p)
        ((hscale.inv (C p.1).radius_pos.ne').smul (contDiffAt_snd.sub hc))
    have hB := hB₀.contMDiffAt.comp p hproj
    have hD₀ := partialFDeriv_contDiffAt (f := fun a ↦ endTime (d a) i) ht v
    have hD := hD₀.contMDiffAt.comp p hproj
    refine ((hB.mul hH).mul hD).contMDiffWithinAt.congr_of_mem (fun q _ ↦ ?_) hp
    simp [endCovector, smul_eq_mul, Function.comp_def, proj]
  · have hdiff : ContinuousAt
        (fun q : A × ℂ ↦ dist q.2 ((d q.1).puncture i) - 3 * (C q.1).radius) (proj p) :=
      (continuousAt_snd.dist hc.continuousAt).sub (continuousAt_const.mul hscale.continuousAt)
    have hpos : ∀ᶠ q in 𝓝 (proj p),
        0 < dist q.2 ((d q.1).puncture i) - 3 * (C q.1).radius :=
      hdiff.tendsto.eventually (lt_mem_nhds (sub_pos.mpr (lt_of_not_ge hnear)))
    have h0 : ContMDiffAt CmplxProduct 𝓘(ℝ) ∞
        (fun q : A × ℂ × M ↦ endCovector (d := d q.1) P (C q.1).radius i q.2.1 q.2.2 v) p := by
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hproj.continuousAt.tendsto.eventually hpos] with q hq
      have hbound : 3 * (C q.1).radius ≤ dist q.2.1 ((d q.1).puncture i) :=
        (sub_pos.mp hq).le
      simp [endCovector, endBump_zero (C q.1).radius_pos hbound]
    exact h0.contMDiffWithinAt

/-- The actual perturbations depend smoothly on the angles and on the source and target points. -/
theorem polygonData_family_smooth {d : (Fin m → ℝ) → PolygonDomain n}
    (C : ∀ a, RadialEnds (d a)) (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U)
    (hr : ContDiffOn ℝ ∞ (fun a ↦ (C a).radius) U)
    (hE : ∀ i : Fin (n + 1), ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ ((C p.1).chart i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0)))) :
    let S : Set ((Fin m → ℝ) × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (polygonData (C p.1) P J hJ).hamiltonianReal p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (polygonData (C p.1) P J hJ).hamiltonianImag p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I))
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2.2
        (((polygonData (C p.1) P J hJ).complexStructure p.2.1).toEndomorphism p.2.2)) S ∧
    ∀ i : Fin (n + 1), ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ ((polygonData (C p.1) P J hJ).endChart i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  let A := Fin m → ℝ
  let S : Set (A × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
  let Q := (𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)
  have hH (v : ℂ) : ContMDiffOn Q 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ oneForm (C p.1) P p.2.1 p.2.2 v) S := by
    simp only [oneForm, sum_apply]
    exact contMDiffOn_finsetSum fun i _ ↦ endCovector_family_smooth C P hU hd hr i v
  refine ⟨hH 1, hH Complex.I, ?_, fun i ↦ by simpa only [polygonData_endChart] using hE i⟩
  simp only [polygonData_complexStructure]
  exact J.toEndomorphism.contMDiff.comp_contMDiffOn (contMDiff_snd.comp contMDiff_snd).contMDiffOn

end JainFirst.Floer.StableEndHamiltonians
