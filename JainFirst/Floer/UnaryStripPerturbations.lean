module

public import JainFirst.Floer.UnaryStripSmooth
import all JainFirst.Floer.PolygonCalculus
import all JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.Floer.UnaryStripSmooth
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.UnaryStripTransport
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.Cards.ClassInvariant3Germ
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Unary Floer perturbations

The inverse strip coordinate uses the inverse Cayley transform, a real
translation and the logarithm cut below the closed upper half-plane. This
choice gives a smooth extension at both boundary edges of the strip. The
Hamiltonian one-form and target structure are obtained by pulling back `H(t) dt`
and `J(t)` in these coordinates.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.UnaryStrip

private def unaryUpperCoordinate (d : PolygonDomain 1) (z : ℂ) : ℂ :=
  fromDisc (z / d.puncture 0) - fromDisc (normalizedInput d)

private theorem puncture_ne_zero (d : PolygonDomain 1) (i : Fin 2) : d.puncture i ≠ 0 :=
  Complex.exp_ne_zero _

private theorem div_puncture_ne_one (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.surface) :
    z / d.puncture 0 ≠ 1 := by
  intro he
  exact hz.2 ⟨0, ((div_eq_one_iff_eq (puncture_ne_zero d 0)).mp he).symm⟩

private theorem unaryUpperCoordinate_chart (d : PolygonDomain 1) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) :
    unaryUpperCoordinate d (unaryFullStripChart d p) = stripExp p.1 p.2 := by
  let w := stripExp p.1 p.2
  let r := fromDisc (normalizedInput d)
  have hw : 0 ≤ w.im := stripExp_im_nonneg hp
  have hr : 0 ≤ (w + r).im := by
    rw [Complex.add_im, show r.im = 0 from fromDisc_normalizedInput_im d, add_zero]
    exact hw
  have h : unaryFullStripChart d p / d.puncture 0 = toDisc (w + r) := by
    change d.puncture 0 * (translateDisc r.re).toFun (toDisc w) / d.puncture 0 = _
    rw [mul_comm (d.puncture 0), mul_div_cancel_right₀ _ (puncture_ne_zero d 0)]
    rw [show (translateDisc r.re).toFun (toDisc w) = toDisc (w + (r.re : ℂ)) from
      translateDisc_cayley r.re hw]
    rw [show (r.re : ℂ) = r from fromDisc_normalizedInput_as_real d]
  rw [unaryUpperCoordinate, h]
  have hinv : fromDisc (toDisc (w + r)) = w + r :=
    I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hr)
  exact congrArg (fun v ↦ v - r) hinv |>.trans (add_sub_cancel_right w r)

private theorem unaryUpperCoordinate_spec (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.surface) :
    0 ≤ (unaryUpperCoordinate d z).im ∧ unaryUpperCoordinate d z ≠ 0 := by
  obtain ⟨p, hp, rfl⟩ := (unaryFullStripChart_bijOn d).surjOn hz
  rw [unaryUpperCoordinate_chart d hp]
  exact ⟨stripExp_im_nonneg hp, stripExp_ne_zero _ _⟩

/-- The length and time coordinates of the full strip, including its two sides. -/
def unaryStripCoordinate (d : PolygonDomain 1) (z : ℂ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (stripLog (unaryUpperCoordinate d z))

/-- The strip coordinate is a left inverse on the whole closed strip. -/
theorem unaryStripCoordinate_chart (d : PolygonDomain 1) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    unaryStripCoordinate d (unaryFullStripChart d p) = p := by
  rw [unaryStripCoordinate, unaryUpperCoordinate_chart d hp, stripLog_stripExp hp]
  rcases p with ⟨s, t⟩
  simp [stripPoint]

/-- The strip coordinate is a right inverse on the punctured closed disc. -/
theorem unaryStripChart_coordinate (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.surface) :
    unaryFullStripChart d (unaryStripCoordinate d z) = z := by
  obtain ⟨p, hp, rfl⟩ := (unaryFullStripChart_bijOn d).surjOn hz
  rw [unaryStripCoordinate_chart d hp]

/-- The inverse coordinate takes values in the closed strip on the punctured closed disc. -/
theorem unaryStripCoordinate_mem (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.surface) :
    unaryStripCoordinate d z ∈ closedStrip := by
  exact stripLog_im_mem (unaryUpperCoordinate_spec d hz).1

private theorem contDiffAt_complex_div {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f g : A → ℂ} {a : A} (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a)
    (hg₀ : g a ≠ 0) : ContDiffAt ℝ ∞ (fun b ↦ f b / g b) a := by
  simpa only [div_eq_mul_inv, Pi.inv_apply] using! hf.mul (hg.inv hg₀)

private theorem contDiffAt_stripCoordinate_comp {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℝ A] {D : A → PolygonDomain 1} {z : A → ℂ} {a : A}
    (h₀ : ContDiffAt ℝ ∞ (fun b ↦ (D b).puncture 0) a)
    (hr : ContDiffAt ℝ ∞ (fun b ↦ fromDisc (normalizedInput (D b))) a)
    (hz : ContDiffAt ℝ ∞ z a) (hs : z a ∈ (D a).surface) :
    ContDiffAt ℝ ∞ (fun b ↦ unaryStripCoordinate (D b) (z b)) a := by
  have hc := contDiffAt_complex_div hz h₀ (puncture_ne_zero (D a) 0)
  have hw : ContDiffAt ℝ ∞ (fun b ↦ unaryUpperCoordinate (D b) (z b)) a :=
    (contDiffAt_complex_div (contDiffAt_const.mul (contDiffAt_const.add hc))
      (contDiffAt_const.sub hc) (sub_ne_zero.mpr (div_puncture_ne_one (D a) hs).symm)).sub hr
  have hspec := unaryUpperCoordinate_spec (D a) hs
  have hl := (analyticAt_clog (rotated_mem_slitPlane hspec.1 hspec.2)
    |>.restrictScalars (𝕜 := ℝ)).contDiffAt.comp a
      (contDiffAt_const.mul hw : ContDiffAt ℝ ∞
        (fun b ↦ -I * unaryUpperCoordinate (D b) (z b)) a)
  have hl' : ContDiffAt ℝ ∞ (fun b ↦ stripLog (unaryUpperCoordinate (D b) (z b))) a :=
    (contDiffAt_complex_div hl.neg contDiffAt_const
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)).add contDiffAt_const
  exact Complex.equivRealProdCLM.contDiff.contDiffAt.comp a hl'

/-- The inverse is ambient smooth at every point of the punctured closed disc. -/
theorem unaryStripCoordinate_contDiffAt (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (unaryStripCoordinate d) z :=
  contDiffAt_stripCoordinate_comp (D := fun _ : ℂ ↦ d) (z := id)
    contDiffAt_const contDiffAt_const contDiffAt_id hz

/-- Smoothness of the actual inverse coordinates in the two angles and the source point. -/
theorem unaryStripCoordinate_family_contDiffAt {m : ℕ}
    {d : (Fin m → ℝ) → PolygonDomain 1} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) {p : (Fin m → ℝ) × ℂ}
    (hp : p.1 ∈ U) (hz : p.2 ∈ (d p.1).surface) :
    ContDiffAt ℝ ∞ (fun q : (Fin m → ℝ) × ℂ ↦ unaryStripCoordinate (d q.1) q.2) p :=
  contDiffAt_stripCoordinate_comp (D := d ∘ Prod.fst) (z := Prod.snd)
    (((contDiffOn_puncture hd 0).contDiffAt (hU.mem_nhds hp)).comp p contDiffAt_fst)
    (((contDiffOn_fromDisc_normalizedInput hd).contDiffAt (hU.mem_nhds hp)).comp p contDiffAt_fst)
    contDiffAt_snd hz

/-- The transverse coordinate on the punctured disc. -/
def unaryTime (d : PolygonDomain 1) (z : ℂ) : ℝ := (unaryStripCoordinate d z).2

/-- Time extends smoothly around each point of the punctured closed disc. -/
theorem unaryTime_contDiffAt (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.surface) :
    ContDiffAt ℝ ∞ (unaryTime d) z := (unaryStripCoordinate_contDiffAt d hz).snd

/-- Evaluation of `dt` in a fixed direction extends smoothly at both sides. -/
theorem unaryTime_differential_contDiffAt (d : PolygonDomain 1) {z : ℂ} (hz : z ∈ d.surface)
    (v : ℂ) : ContDiffAt ℝ ∞ (fun w ↦ fderiv ℝ (unaryTime d) w v) z :=
  ((unaryTime_contDiffAt d hz).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

set_option maxHeartbeats 800000 in
/-- Time and its source differential both vary smoothly with the angles. -/
theorem unaryTime_family_contDiffAt {m : ℕ}
    {d : (Fin m → ℝ) → PolygonDomain 1} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) {p : (Fin m → ℝ) × ℂ}
    (hp : p.1 ∈ U) (hz : p.2 ∈ (d p.1).surface) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun q : (Fin m → ℝ) × ℂ ↦ unaryTime (d q.1) q.2) p ∧
    ContDiffAt ℝ ∞ (fun q : (Fin m → ℝ) × ℂ ↦ fderiv ℝ (unaryTime (d q.1)) q.2 v) p := by
  let A := (Fin m → ℝ) × ℂ
  let F : A → ℝ := fun q ↦ unaryTime (d q.1) q.2
  have ht : ContDiffAt ℝ ∞ F p :=
    (unaryStripCoordinate_family_contDiffAt hU hd hp hz).snd
  refine ⟨ht, ?_⟩
  let G : A × ℂ → A := fun q ↦ (q.1.1, q.2)
  have ha : ContDiff ℝ ∞ (Prod.fst : A → (Fin m → ℝ)) := contDiff_fst
  have hl : ContDiff ℝ ∞ (Prod.fst : A × ℂ → A) := contDiff_fst
  have hr : ContDiff ℝ ∞ (Prod.snd : A × ℂ → ℂ) := contDiff_snd
  have hproj : ContDiffAt ℝ ∞ G (p, p.2) := ((ha.comp hl).prodMk hr).contDiffAt
  have hcomp : ContDiffAt ℝ ∞ (F ∘ G) (p, p.2) :=
    ContDiffAt.comp (p, p.2) (g := F) (f := G) ht hproj
  let f : A → ℂ → ℝ := fun q ↦ unaryTime (d q.1)
  have hpartial : ContDiffAt ℝ ∞ f.uncurry (p, p.2) := hcomp
  have hdt : ContDiffAt ℝ ∞ (fun q : A ↦ fderiv ℝ (f q) q.2) p :=
    ContDiffAt.fderiv (f := f) (g := Prod.snd) hpartial contDiffAt_snd (by simp)
  exact hdt.clm_apply contDiffAt_const

/-- The transported full-strip parametrization is smooth on the closed strip. -/
theorem unaryFullStripChart_contDiffOn (d : PolygonDomain 1) :
    ContDiffOn ℝ ∞ (unaryFullStripChart d) closedStrip := by
  have hs : ContDiffOn ℝ ∞ (shiftedStripChart 0) closedStrip :=
    fun _ hp ↦ (contDiffAt_shiftedStripChart 0 hp).contDiffWithinAt
  have h : ContDiffOn ℝ ∞ fullStripChart closedStrip := hs.congr fun p _ ↦ by
    rw [shiftedStripChart_apply, add_zero]
  exact (normalizeUnaryDomain d).contDiffOn_closedDisc.comp h
    (fun _ hp ↦ (fullStripChart_bijOn.mapsTo hp).1)

theorem unaryTime_fullStripChart (d : PolygonDomain 1) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    unaryTime d (unaryFullStripChart d p) = p.2 :=
  congrArg Prod.snd (unaryStripCoordinate_chart d hp)

theorem unaryTime_endChart (d : PolygonDomain 1) (i : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) :
    unaryTime d ((unaryEndChart d i).toFun p) = p.2 := by
  rw [unaryEndChart_apply, canonicalEndChart_apply]
  change (unaryStripCoordinate d (unaryFullStripChart d (p.1 + endOffset i, p.2))).2 = p.2
  rw [unaryStripCoordinate_chart d (show (p.1 + endOffset i, p.2) ∈ closedStrip from hp.2)]

/-- A marked automorphism changes only length, so the time coordinate is intrinsic. -/
theorem unaryTime_automorphism (d e : PolygonDomain 1) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) {z : ℂ} (hz : z ∈ d.surface) :
    unaryTime e (f.toFun z) = unaryTime d z := by
  obtain ⟨p, hp, rfl⟩ := (unaryFullStripChart_bijOn d).surjOn hz
  obtain ⟨shift, hshift⟩ := unaryFullStripChart_equivariant d e f hf
  rw [hshift p hp]
  change (unaryStripCoordinate e (unaryFullStripChart e (p.1 + shift, p.2))).2 =
    (unaryStripCoordinate d (unaryFullStripChart d p)).2
  rw [unaryStripCoordinate_chart d hp,
    unaryStripCoordinate_chart e (show (p.1 + shift, p.2) ∈ closedStrip from hp)]

private theorem uniqueDiffOn_closedStrip : UniqueDiffOn ℝ closedStrip := by
  rw [show closedStrip = (univ : Set ℝ) ×ˢ Icc 0 1 by ext p; simp]
  apply uniqueDiffOn_convex (convex_univ.prod (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1))
  refine ⟨(0, 1 / 2), ?_⟩
  rw [interior_prod_eq, interior_univ, interior_Icc]
  exact ⟨mem_univ _, by norm_num⟩

private theorem uniqueDiffOn_endHalfStrip (out : Bool) : UniqueDiffOn ℝ (endHalfStrip out) := by
  cases out
  · apply uniqueDiffOn_convex ((convex_Ici (𝕜 := ℝ) (0 : ℝ)).prod
      (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1))
    exact ⟨(1, 1 / 2), (mem_interior_endHalfStrip_iff false _).mpr (by norm_num)⟩
  · apply uniqueDiffOn_convex ((convex_Iic (𝕜 := ℝ) (0 : ℝ)).prod
      (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1))
    exact ⟨(-1, 1 / 2), (mem_interior_endHalfStrip_iff true _).mpr (by norm_num)⟩

private theorem fderivWithin_pullback_time (d : PolygonDomain 1)
    {f : (ℝ × ℝ) → ℂ} {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ U) (hf : ContDiffWithinAt ℝ ∞ f U p) (hU : UniqueDiffOn ℝ U)
    (hmem : f p ∈ d.surface) (ht : EqOn (unaryTime d ∘ f) Prod.snd U) (v : ℝ × ℝ) :
    fderiv ℝ (unaryTime d) (f p) (fderivWithin ℝ f U p v) = v.2 := by
  have he := (hf.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have htime := ((unaryTime_contDiffAt d hmem).differentiableAt (by simp)).hasFDerivAt
  have hc := htime.comp_hasFDerivWithinAt p he
  have hs := (hc.congr' ht.symm hp).fderivWithin (hU p hp)
  have hd : fderivWithin ℝ (Prod.snd : (ℝ × ℝ) → ℝ) U p =
      ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt.fderivWithin (hU p hp)
  rw [hd] at hs
  exact (congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ ↦ A v) hs).symm

/-- The full-strip pullback of the inverse time differential is `dt` on the closed strip. -/
theorem unaryTime_differential_fullStripChart (d : PolygonDomain 1) {p : ℝ × ℝ}
    (hp : p ∈ closedStrip) (v : ℝ × ℝ) :
    fderiv ℝ (unaryTime d) (unaryFullStripChart d p)
      (fderivWithin ℝ (unaryFullStripChart d) closedStrip p v) = v.2 :=
  fderivWithin_pullback_time d hp (unaryFullStripChart_contDiffOn d p hp)
    uniqueDiffOn_closedStrip ((unaryFullStripChart_bijOn d).mapsTo hp)
    (fun _ hq ↦ unaryTime_fullStripChart d hq) v

/-- Pulling back the disc time differential by the actual end chart gives `dt`,
also at the two sides and the cutoff of the half-strip. -/
theorem unaryTime_differential_endChart (d : PolygonDomain 1) (i : Fin 2) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    fderiv ℝ (unaryTime d) ((unaryEndChart d i).toFun p)
      (fderivWithin ℝ (unaryEndChart d i).toFun (endHalfStrip (decide (i = 0))) p v) = v.2 :=
  fderivWithin_pullback_time d hp ((unaryEndChart d i).smooth p hp)
    (uniqueDiffOn_endHalfStrip _) ((unaryEndChart d i).mapsTo_surface hp)
    (fun _ hq ↦ unaryTime_endChart d i hq) v

/-- The intrinsic time differential is equivariant up to the boundary of the disc. -/
theorem unaryTime_differential_automorphism (d e : PolygonDomain 1) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) {z : ℂ} (hz : z ∈ d.surface) (v : ℂ) :
    fderiv ℝ (unaryTime e) (f.toFun z) (fderivWithin ℝ f.toFun closedDisc z v) =
      fderiv ℝ (unaryTime d) z v := by
  have hF₀ := (f.contDiffOn_closedDisc z hz.1).differentiableWithinAt (by simp)
  have hF := hF₀.hasFDerivWithinAt.mono (show d.surface ⊆ closedDisc from fun _ hp ↦ hp.1)
  have ht := ((unaryTime_contDiffAt e (d.mapsTo_surface_of_punctures f hf hz)).differentiableAt
    (by simp)).hasFDerivAt
  have hc := ht.comp_hasFDerivWithinAt z hF
  have hs := (hc.congr' (fun w hw ↦ (unaryTime_automorphism d e f hf hw).symm) hz).fderivWithin
    (d.uniqueDiffOn_surface z hz)
  have hD := ((unaryTime_contDiffAt d hz).differentiableAt (by simp)).hasFDerivAt
  rw [hD.hasFDerivWithinAt.fderivWithin (d.uniqueDiffOn_surface z hz)] at hs
  exact (congrArg (fun A : ℂ →L[ℝ] ℝ ↦ A v) hs).symm

private theorem unaryTime_boundary (d : PolygonDomain 1) {z : ℂ}
    (hz : z ∈ d.surface) (hb : z ∈ discBoundary) : unaryTime d z = 0 ∨ unaryTime d z = 1 := by
  let p := unaryStripCoordinate d z
  have hp : p.2 ∈ Icc (0 : ℝ) 1 := unaryStripCoordinate_mem d hz
  rcases eq_or_lt_of_le hp.1 with h₀ | h₀
  · exact Or.inl h₀.symm
  rcases lt_or_eq_of_le hp.2 with h₁ | h₁
  · have him := stripExp_im_pos (s := p.1) ⟨h₀, h₁⟩
    have hc : fullStripChart p ∈ openDisc := by
      rw [fullStripChart, mem_ball_zero_iff]
      exact (norm_sub_I_div_add_I_lt_one_iff (add_I_ne_zero_of_im_nonneg him.le)).mpr him
    have hd : unaryFullStripChart d p ∈ openDisc := (normalizeUnaryDomain d).interior hc
    rw [show unaryFullStripChart d p = z from unaryStripChart_coordinate d hz] at hd
    exact ((mem_ball_zero_iff.mp hd).ne (mem_sphere_zero_iff_norm.mp hb)).elim
  · exact Or.inr h₁

private theorem unaryTime_differential_side (d : PolygonDomain 1) (i : Fin 2)
    {z : ℂ} (hz : z ∈ d.side i) : fderiv ℝ (unaryTime d) z (I * z) = 0 := by
  obtain ⟨a, ha, rfl⟩ := hz
  let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * I)
  have hγ : HasDerivAt γ (I * γ a) a := by
    have h := ((Complex.ofRealCLM.hasFDerivAt (x := a)).hasDerivAt.mul_const I).cexp
    simpa [γ, mul_comm] using h
  have haS : γ a ∈ d.surface := d.side_subset_surface i ⟨a, ha, rfl⟩
  have hγb (t : ℝ) : γ t ∈ discBoundary := by
    change Complex.exp ((t : ℂ) * I) ∈ discBoundary
    rw [mem_sphere_zero_iff_norm, Complex.norm_exp, Complex.mul_re]
    simp
  have hd := ((unaryTime_contDiffAt d haS).differentiableAt (by simp)).hasFDerivAt
  have hc := hd.comp_hasDerivAt a hγ
  let T := unaryTime d ∘ γ
  let dt := fderiv ℝ (unaryTime d) (γ a) (I * γ a)
  have hp : (fun t ↦ T t * (T t - 1)) =ᶠ[𝓝 a] fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with t ht
    have htS : γ t ∈ d.surface := d.side_subset_surface i ⟨t, ht, rfl⟩
    rcases unaryTime_boundary d htS (hγb t) with h₀ | h₁
    · simp [T, h₀]
    · simp [T, h₁]
  have hzero := (hasDerivAt_const a (0 : ℝ)).congr_of_eventuallyEq hp
  have heq := (hc.mul (hc.sub_const 1)).unique hzero
  change dt * (unaryTime d (γ a) - 1) + unaryTime d (γ a) * dt = 0 at heq
  change dt = 0
  rcases unaryTime_boundary d haS (hγb a) with h₀ | h₁
  · rw [h₀] at heq
    linarith
  · rw [h₁] at heq
    linarith

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private def hamiltonianCoefficient (D : StripData form) (d : PolygonDomain 1) (v : ℂ)
    (z : ℂ) (x : M) : ℝ :=
  fderiv ℝ (unaryTime d) z v * D.hamiltonian (unaryTime d z, x)

omit [IsManifold I ∞ M] in
private theorem timeAndTarget_smooth (d : PolygonDomain 1) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) (𝓘(ℝ).prod I) ∞
      (fun p : ℂ × M ↦ (unaryTime d p.1, p.2)) (d.surface ×ˢ univ) := by
  have ht : ContDiffOn ℝ ∞ (unaryTime d) d.surface :=
    fun z hz ↦ (unaryTime_contDiffAt d hz).contDiffWithinAt
  have hf : MapsTo (Prod.fst : ℂ × M → ℂ) (d.surface ×ˢ univ) d.surface := fun _ hp ↦ hp.1
  exact (ht.contMDiffOn.comp contMDiffOn_fst hf).prodMk contMDiffOn_snd

private theorem hamiltonianCoefficient_smooth (D : StripData form) (d : PolygonDomain 1) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ hamiltonianCoefficient D d v p.1 p.2) (d.surface ×ˢ univ) := by
  have hdt : ContDiffOn ℝ ∞ (fun z ↦ fderiv ℝ (unaryTime d) z v) d.surface :=
    fun z hz ↦ (unaryTime_differential_contDiffAt d hz v).contDiffWithinAt
  have hf : MapsTo (Prod.fst : ℂ × M → ℂ) (d.surface ×ˢ univ) d.surface := fun _ hp ↦ hp.1
  exact (hdt.contMDiffOn.comp contMDiffOn_fst hf).mul
    (D.hamiltonian.contMDiff.comp_contMDiffOn (timeAndTarget_smooth d))

private theorem freezeSmooth_endomorphism (D : StripData form) (t : ℝ) (x : M) :
    (D.complexStructure.freezeSmooth t).toEndomorphism x =
      D.complexStructure.tangentEndomorphism (t, x) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact D.complexStructure.freeze_apply t x v

/-- Actual perturbation data for the two-punctured disc from one pair's strip data. -/
def polygonData (D : StripData form) (d : PolygonDomain 1) : PolygonData d form where
  hamiltonianReal := hamiltonianCoefficient D d 1
  hamiltonianImag := hamiltonianCoefficient D d Complex.I
  smoothReal := hamiltonianCoefficient_smooth D d 1
  smoothImag := hamiltonianCoefficient_smooth D d Complex.I
  complexStructure := fun z ↦ D.complexStructure.freezeSmooth (unaryTime d z)
  smoothStructure := by
    simpa only [freezeSmooth_endomorphism, Function.comp_def] using
      D.complexStructure.contMDiff_tangentEndomorphism.comp_contMDiffOn (timeAndTarget_smooth d)
  compatible z _ := ⟨SmoothTwoForm.invariant_iff.mpr (by
    intro x v w
    change form.eval₂ x ((D.complexStructure.freezeSmooth _).toEndomorphism x v)
      ((D.complexStructure.freezeSmooth _).toEndomorphism x w) = _
    rw [freezeSmooth_endomorphism]
    exact D.invariant (unaryTime d z) x v w), SmoothTwoForm.tames_iff.mpr (by
    intro x v hv
    change 0 < form.eval₂ x v ((D.complexStructure.freezeSmooth _).toEndomorphism x v)
    rw [freezeSmooth_endomorphism]
    exact D.tame (unaryTime d z) x v hv)⟩
  endChart := unaryEndChart d
  separatedEnds := unaryEndChart_separated d

@[simp] theorem polygonData_endChart (D : StripData form) (d : PolygonDomain 1) (i : Fin 2) :
    (polygonData D d).endChart i = unaryEndChart d i := by
  unfold polygonData
  rfl

@[simp] theorem polygonData_endomorphism (D : StripData form) (d : PolygonDomain 1)
    (z : ℂ) (x : M) :
    ((polygonData D d).complexStructure z).toEndomorphism x =
      D.complexStructure.tangentEndomorphism (unaryTime d z, x) := by
  unfold polygonData
  exact freezeSmooth_endomorphism D _ x

/-- Evaluation of the constructed one-form on an arbitrary real disc tangent. -/
theorem polygonData_oneForm (D : StripData form) (d : PolygonDomain 1)
    (z v : ℂ) (x : M) :
    v.re * (polygonData D d).hamiltonianReal z x +
      v.im * (polygonData D d).hamiltonianImag z x =
        fderiv ℝ (unaryTime d) z v * D.hamiltonian (unaryTime d z, x) := by
  let A := fderiv ℝ (unaryTime d) z
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hA : A v = v.re * A 1 + v.im * A Complex.I := by
    calc
      A v = A (v.re • (1 : ℂ) + v.im • Complex.I) := congrArg A hv.symm
      _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change v.re * (A 1 * _) + v.im * (A Complex.I * _) = A v * _
  rw [hA]
  ring

/-- In the full closed-strip coordinates, the constructed perturbations are exactly
the given Hamiltonian one-form and target structure. -/
theorem polygonData_fullStrip (D : StripData form) (d : PolygonDomain 1)
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) (x : M) :
    let z := unaryFullStripChart d p
    (∀ v : ℝ × ℝ,
      let w := fderivWithin ℝ (unaryFullStripChart d) closedStrip p v
      w.re * (polygonData D d).hamiltonianReal z x +
        w.im * (polygonData D d).hamiltonianImag z x = v.2 * D.hamiltonian (p.2, x)) ∧
    ((polygonData D d).complexStructure z).toEndomorphism x =
      D.complexStructure.tangentEndomorphism (p.2, x) := by
  dsimp only
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [polygonData_oneForm, unaryTime_differential_fullStripChart d hp,
      unaryTime_fullStripChart d hp]
  · rw [polygonData_endomorphism, unaryTime_fullStripChart d hp]

/-- Each closed half-strip has exactly its prescribed unary pair perturbation. -/
theorem polygonData_matchesEnds (D : StripData form) (d : PolygonDomain 1)
    (i : Fin 2) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let aux := polygonData D d
    let e := aux.endChart i
    let U := endHalfStrip (decide (i = 0))
    (∀ v : ℝ × ℝ,
      let w := fderivWithin ℝ e.toFun U p v
      w.re * aux.hamiltonianReal (e.toFun p) x +
        w.im * aux.hamiltonianImag (e.toFun p) x = v.2 * D.hamiltonian (p.2, x)) ∧
    (aux.complexStructure (e.toFun p)).toEndomorphism x =
      D.complexStructure.tangentEndomorphism (p.2, x) := by
  dsimp only
  rw [polygonData_endChart]
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [polygonData_oneForm, unaryTime_differential_endChart d i hp, unaryTime_endChart d i hp]
  · rw [polygonData_endomorphism, unaryTime_endChart d i hp]

/-- A marked-disc reparametrization pulls back the unary one-form and structure exactly. -/
theorem polygonData_automorphism (D : StripData form) (d e : PolygonDomain 1)
    (f : DiscAutomorphism) (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i)
    {z : ℂ} (hz : z ∈ d.surface) (x : M) :
    (∀ v : ℂ,
      let df := fderivWithin ℝ f.toFun closedDisc z v
      df.re * (polygonData D e).hamiltonianReal (f.toFun z) x +
        df.im * (polygonData D e).hamiltonianImag (f.toFun z) x =
      v.re * (polygonData D d).hamiltonianReal z x +
        v.im * (polygonData D d).hamiltonianImag z x) ∧
    ((polygonData D e).complexStructure (f.toFun z)).toEndomorphism x =
      ((polygonData D d).complexStructure z).toEndomorphism x := by
  refine ⟨fun v ↦ ?_, ?_⟩
  · dsimp only
    rw [polygonData_oneForm, polygonData_oneForm,
      unaryTime_differential_automorphism d e f hf hz v, unaryTime_automorphism d e f hf hz]
  · rw [polygonData_endomorphism, polygonData_endomorphism, unaryTime_automorphism d e f hf hz]

/-- The Hamiltonian one-form vanishes on the tangent to either open side. -/
theorem polygonData_zeroBoundary (D : StripData form) (d : PolygonDomain 1) (i : Fin 2)
    {z : ℂ} (hz : z ∈ d.side i) (x : M) :
    (Complex.I * z).re * (polygonData D d).hamiltonianReal z x +
      (Complex.I * z).im * (polygonData D d).hamiltonianImag z x = 0 := by
  rw [polygonData_oneForm, unaryTime_differential_side d i hz, zero_mul]

/-- The actual unary one-form, target structure and end charts vary smoothly with
the marked angles in the sense of `V3.SmoothDomainDependence`. -/
theorem polygonData_family_smooth (D : StripData form) {m : ℕ}
    {d : (Fin m → ℝ) → PolygonDomain 1} {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    (hd : ContDiffOn ℝ ∞ (fun a ↦ (d a).angle) U) :
    let S : Set ((Fin m → ℝ) × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (polygonData D (d p.1)).hamiltonianReal p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I)) 𝓘(ℝ) ∞
      (fun p ↦ (polygonData D (d p.1)).hamiltonianImag p.2.1 p.2.2) S ∧
    ContMDiffOn ((𝓘(ℝ, Fin m → ℝ)).prod ((𝓘(ℝ, ℂ)).prod I))
      (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) p.2.2
        (((polygonData D (d p.1)).complexStructure p.2.1).toEndomorphism p.2.2)) S ∧
    ∀ i : Fin 2, ContDiffOn ℝ ∞
      (fun p : (Fin m → ℝ) × (ℝ × ℝ) ↦ ((polygonData D (d p.1)).endChart i).toFun p.2)
      (U ×ˢ endHalfStrip (decide (i = 0))) := by
  let A := Fin m → ℝ
  let Q : Set (A × ℂ) := {p | p.1 ∈ U ∧ p.2 ∈ (d p.1).surface}
  let S : Set (A × ℂ × M) := {p | p.1 ∈ U ∧ p.2.1 ∈ (d p.1).surface}
  let P := (𝓘(ℝ, A)).prod ((𝓘(ℝ, ℂ)).prod I)
  let π : (A × ℂ × M) → A × ℂ := fun p ↦ (p.1, p.2.1)
  have hπ : ContMDiffOn P 𝓘(ℝ, A × ℂ) ∞ π S :=
    contMDiffOn_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).contMDiffOn)
  have hmaps : MapsTo π S Q := fun _ hp ↦ hp
  have ht : ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ unaryTime (d p.1) p.2) Q :=
    fun _ hp ↦ (unaryTime_family_contDiffAt hU hd hp.1 hp.2 1).1.contDiffWithinAt
  have hdt (v : ℂ) :
      ContDiffOn ℝ ∞ (fun p : A × ℂ ↦ fderiv ℝ (unaryTime (d p.1)) p.2 v) Q :=
    fun _ hp ↦ (unaryTime_family_contDiffAt hU hd hp.1 hp.2 v).2.contDiffWithinAt
  have hpair : ContMDiffOn P (𝓘(ℝ).prod I) ∞
      (fun p : A × ℂ × M ↦ (unaryTime (d p.1) p.2.1, p.2.2)) S :=
    (ht.contMDiffOn.comp hπ hmaps).prodMk ((contMDiff_snd.comp contMDiff_snd).contMDiffOn)
  have hH (v : ℂ) : ContMDiffOn P 𝓘(ℝ) ∞
      (fun p : A × ℂ × M ↦ hamiltonianCoefficient D (d p.1) v p.2.1 p.2.2) S :=
    ((hdt v).contMDiffOn.comp hπ hmaps).mul (D.hamiltonian.contMDiff.comp_contMDiffOn hpair)
  refine ⟨hH 1, hH Complex.I, ?_,
    fun i ↦ by simpa only [polygonData_endChart] using unaryEndChart_contDiffOn hd i⟩
  simpa only [polygonData_endomorphism, Function.comp_def] using
    D.complexStructure.contMDiff_tangentEndomorphism.comp_contMDiffOn hpair

end JainFirst.Floer.UnaryStrip
