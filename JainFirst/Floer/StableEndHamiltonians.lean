module

public import JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.UnaryStripCharts
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Floer.PolygonCalculus
import all JainFirst.Floer.V4.Cards.NodesDomains
import all TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-!
# Hamiltonian extensions for separated radial strip ends

Each end gets the one-form `H(t) dt` multiplied by a radial cutoff. The cutoff
is one on the chosen end and vanishes before the local inverse coordinate can
be singular at the opposite point of the circle. Summing gives a smooth
one-form with the exact prescribed restrictions on each selected half-strip.
-/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Floer.StableEndHamiltonians

open UnaryStrip

private def rotation (ζ : ℂ) : ℂ →L[ℝ] ℂ :=
  ((-ζ)⁻¹ • (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ

private theorem rotation_apply (ζ z : ℂ) : rotation ζ z = z / (-ζ) := by
  simp [rotation, smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem norm_puncture {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    ‖d.puncture i‖ = 1 := mem_sphere_zero_iff_norm.mp (d.puncture_mem_discBoundary i)

private theorem puncture_ne_zero {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    d.puncture i ≠ 0 := Complex.exp_ne_zero _

private theorem dist_antipodal {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    dist (-d.puncture i) (d.puncture i) = 2 := by
  rw [dist_eq_norm, show -d.puncture i - d.puncture i = (-2 : ℂ) * d.puncture i by ring,
    norm_mul, norm_puncture]
  norm_num

private theorem rotation_mem_surface {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    {z : ℂ} (hz : z ∈ d.surface) (hdist : dist z (d.puncture i) < 2) :
    rotation (d.puncture i) z ∈ canonicalDomain.surface := by
  rw [rotation_apply, mem_canonicalSurface]
  have hw := mem_closedBall_zero_iff.mp hz.1
  have hne := neg_ne_zero.mpr (puncture_ne_zero d i)
  refine ⟨mem_closedBall_zero_iff.mpr ?_, ?_, ?_⟩
  · simpa only [norm_div, norm_neg, norm_puncture, div_one] using hw
  · intro he
    have h := (div_eq_iff hne).mp he
    rw [one_mul] at h
    rw [h, dist_antipodal] at hdist
    exact (lt_irrefl _ hdist)
  · intro he
    have h := (div_eq_iff hne).mp he
    rw [neg_one_mul, neg_neg] at h
    exact hz.2 ⟨i, h.symm⟩

private theorem rotation_mem_boundary {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    {z : ℂ} (hz : z ∈ discBoundary) : rotation (d.puncture i) z ∈ discBoundary := by
  rw [mem_sphere_zero_iff_norm, rotation_apply, norm_div, norm_neg, norm_puncture, div_one]
  exact mem_sphere_zero_iff_norm.mp hz

private theorem canonicalTime_fullStripChart {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    unaryTime canonicalDomain (fullStripChart p) = p.2 := by
  have hC : fromDisc (toDisc (stripExp p.1 p.2)) = stripExp p.1 p.2 :=
    I_mul_one_add_sub_I_div_add_I_div_one_sub
      (add_I_ne_zero_of_im_nonneg (stripExp_im_nonneg hp))
  have hneg : fromDisc (-1) = 0 := by simp [fromDisc]
  change (stripLog (fromDisc (fullStripChart p / canonicalDomain.puncture 0) -
    fromDisc (canonicalDomain.puncture 1 / canonicalDomain.puncture 0))).im = _
  rw [puncture_zero, puncture_one, div_one, div_one, hneg, sub_zero, fullStripChart, hC,
    stripLog_stripExp hp]
  simp [stripPoint]

private theorem canonicalTime_tangent {z : ℂ}
    (hz : z ∈ canonicalDomain.surface) (hb : z ∈ discBoundary) :
    fderiv ℝ (unaryTime canonicalDomain) z (Complex.I * z) = 0 := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I) * z
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ : HasDerivAt γ (Complex.I * z) 0 := by
    have h := ((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.mul_const
      Complex.I).cexp.mul_const z
    simpa [γ] using h
  have hγb (t : ℝ) : γ t ∈ discBoundary := by
    rw [mem_sphere_zero_iff_norm]
    change ‖Complex.exp ((t : ℂ) * Complex.I) * z‖ = 1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mem_sphere_zero_iff_norm.mp hb, mul_one]
  have hevent : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ canonicalDomain.surface := by
    have hnear := canonicalDomain.isOpen_compl_punctures.mem_nhds hz.2
    have hc := hγ.continuousAt.tendsto
    rw [hγ0] at hc
    filter_upwards [hc.eventually_mem hnear] with t ht
    exact ⟨sphere_subset_closedBall (hγb t), ht⟩
  let T := unaryTime canonicalDomain ∘ γ
  let dt := fderiv ℝ (unaryTime canonicalDomain) z (Complex.I * z)
  have hd := ((unaryTime_contDiffAt canonicalDomain hz).differentiableAt (by simp)).hasFDerivAt
  have hT : HasDerivAt T dt 0 := hd.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hp : (fun t ↦ T t * (T t - 1)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [hevent] with t ht
    rcases unaryTime_boundary canonicalDomain ht (hγb t) with h₀ | h₁
    · simp [T, h₀]
    · simp [T, h₁]
  have hzero := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hp
  have heq := (hT.mul (hT.sub_const 1)).unique hzero
  change dt * (unaryTime canonicalDomain (γ 0) - 1) +
    unaryTime canonicalDomain (γ 0) * dt = 0 at heq
  rw [hγ0] at heq
  change dt = 0
  rcases unaryTime_boundary canonicalDomain hz hb with h₀ | h₁
  · rw [h₀] at heq
    linarith
  · rw [h₁] at heq
    linarith

private def endTime {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (z : ℂ) : ℝ :=
  let t := unaryTime canonicalDomain (rotation (d.puncture i) z)
  if i = 0 then 1 - t else t

private theorem endTime_eq_fun {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    endTime d i =
      if i = 0 then (fun _ : ℂ ↦ (1 : ℝ)) - (unaryTime canonicalDomain ∘ rotation (d.puncture i))
      else unaryTime canonicalDomain ∘ rotation (d.puncture i) := by
  funext z
  by_cases hi : i = 0 <;> simp [endTime, hi]

private theorem endTime_contDiffAt {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    {z : ℂ} (hz : z ∈ d.surface) (hdist : dist z (d.puncture i) < 2) :
    ContDiffAt ℝ ∞ (endTime d i) z := by
  let R := rotation (d.puncture i)
  have h := (unaryTime_contDiffAt canonicalDomain (rotation_mem_surface d i hz hdist)).comp z
    R.contDiff.contDiffAt
  rw [endTime_eq_fun]
  by_cases hi : i = 0
  · rw [ite_eq_left hi]
    exact contDiffAt_const.sub h
  · rw [ite_eq_right hi]
    exact h

private theorem endTime_tangent {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    {z : ℂ} (hz : z ∈ d.surface) (hb : z ∈ discBoundary)
    (hdist : dist z (d.puncture i) < 2) : fderiv ℝ (endTime d i) z (Complex.I * z) = 0 := by
  let R := rotation (d.puncture i)
  let U := unaryTime canonicalDomain
  have hsu : R z ∈ canonicalDomain.surface := rotation_mem_surface d i hz hdist
  have hbu : R z ∈ discBoundary := rotation_mem_boundary d i hb
  have h := ((unaryTime_contDiffAt canonicalDomain hsu).differentiableAt (by simp)).hasFDerivAt.comp z
    R.hasFDerivAt
  have hv : R (Complex.I * z) = Complex.I * R z := by simp [R, rotation_apply, mul_div_assoc]
  have hzero : ((fderiv ℝ U (R z)).comp R) (Complex.I * z) = 0 := by
    rw [ContinuousLinearMap.comp_apply, hv]
    exact canonicalTime_tangent hsu hbu
  rw [endTime_eq_fun]
  by_cases hi : i = 0
  · have hdiff := (hasFDerivAt_const (1 : ℝ) z).sub h
    rw [ite_eq_left hi]
    change (fderiv ℝ ((fun _ : ℂ ↦ (1 : ℝ)) - (U ∘ R)) z) (Complex.I * z) = 0
    rw [hdiff.fderiv]
    have hval : fderiv ℝ (unaryTime canonicalDomain) (R z) (R (Complex.I * z)) = 0 := hzero
    simp [hval]
  · rw [ite_eq_right hi]
    change (fderiv ℝ (U ∘ R) z) (Complex.I * z) = 0
    rw [h.fderiv, hzero]

/-- The actual radial end chart used to calculate the local time coordinate. -/
def radialEndMap {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (a : ℝ)
    (p : ℝ × ℝ) : ℂ :=
  -d.puncture i * fullStripChart (if i = 0 then (-p.1 + a, 1 - p.2) else (p.1 + a, p.2))

private theorem endTime_radialEndMap {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1))
    (a : ℝ) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) :
    endTime d i (radialEndMap d i a p) = p.2 := by
  have hrot (j : Fin (n + 1)) (w : ℂ) : rotation (d.puncture j) (-d.puncture j * w) = w := by
    rw [rotation_apply, mul_comm, mul_div_cancel_right₀ _ (neg_ne_zero.mpr (puncture_ne_zero d j))]
  by_cases hi : i = 0
  · simp only [endTime, radialEndMap, hi, ite_true, hrot]
    have ht : 1 - p.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hp.2.2, sub_le_self _ hp.2.1⟩
    rw [canonicalTime_fullStripChart (show (-p.1 + a, 1 - p.2) ∈ closedStrip from ht)]
    ring
  · simp only [endTime, radialEndMap, hi, ite_false, hrot]
    exact canonicalTime_fullStripChart (show (p.1 + a, p.2) ∈ closedStrip from hp.2)

private def baseBump : ContDiffBump (0 : ℂ) := ⟨2, 3, by norm_num, by norm_num⟩

private def endBump (ζ : ℂ) (r : ℝ) (z : ℂ) : ℝ := baseBump (r⁻¹ • (z - ζ))

private theorem norm_scaled_sub {r : ℝ} (hr : 0 < r) (z ζ : ℂ) :
    ‖r⁻¹ • (z - ζ)‖ = dist z ζ / r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), dist_eq_norm, div_eq_inv_mul]

private theorem endBump_one {ζ z : ℂ} {r : ℝ} (hr : 0 < r) (hz : dist z ζ ≤ 2 * r) :
    endBump ζ r z = 1 :=
  baseBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr (by
    change ‖r⁻¹ • (z - ζ)‖ ≤ 2
    rw [norm_scaled_sub hr, div_le_iff₀ hr]
    exact hz))

private theorem endBump_zero {ζ z : ℂ} {r : ℝ} (hr : 0 < r) (hz : 3 * r ≤ dist z ζ) :
    endBump ζ r z = 0 :=
  baseBump.zero_of_le_dist (by
    change (3 : ℝ) ≤ dist (r⁻¹ • (z - ζ)) 0
    rw [dist_zero_right, norm_scaled_sub hr, le_div_iff₀ hr]
    exact hz)

private theorem endBump_contDiff (ζ : ℂ) (r : ℝ) : ContDiff ℝ ∞ (endBump ζ r) :=
  baseBump.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul _)

/-- The quantitative neighborhood data for an already constructed radial chart family. -/
structure RadialEnds {n : ℕ} (d : PolygonDomain n) where
  radius : ℝ
  radius_pos : 0 < radius
  radius_lt : 3 * radius < 2
  cutoff : ℝ
  chart : ∀ i, StripLikeEnd d i
  map_eq : ∀ i p, (chart i).toFun p = radialEndMap d i cutoff p
  image_close : ∀ i p, p ∈ endHalfStrip (decide (i = 0)) →
    dist ((chart i).toFun p) (d.puncture i) ≤ 2 * radius
  centres_separated : ∀ i j, i ≠ j → 5 * radius < dist (d.puncture i) (d.puncture j)

variable {n : ℕ} {d : PolygonDomain n}

private theorem RadialEnds.disjoint (C : RadialEnds d) :
    Pairwise fun i j ↦
      Disjoint ((C.chart i).toFun '' endHalfStrip (decide (i = 0)))
        ((C.chart j).toFun '' endHalfStrip (decide (j = 0))) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro z ⟨p, hp, hpz⟩ ⟨q, hq, hqz⟩
  have hi := C.image_close i p hp
  have hj := C.image_close j q hq
  rw [hpz, dist_comm] at hi
  rw [hqz] at hj
  have h := dist_triangle (d.puncture i) z (d.puncture j)
  linarith [C.centres_separated i j hij, C.radius_pos]

private theorem endTime_chart (C : RadialEnds d) (i : Fin (n + 1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) : endTime d i ((C.chart i).toFun p) = p.2 := by
  rw [C.map_eq]
  exact endTime_radialEndMap d i C.cutoff hp

private theorem endTime_differential_chart (C : RadialEnds d) (i : Fin (n + 1)) {p : ℝ × ℝ}
    (hp : p ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    fderiv ℝ (endTime d i) ((C.chart i).toFun p)
      (fderivWithin ℝ (C.chart i).toFun (endHalfStrip (decide (i = 0))) p v) = v.2 := by
  let e := C.chart i
  let U := endHalfStrip (decide (i = 0))
  have hdist : dist (e.toFun p) (d.puncture i) < 2 := by
    linarith [C.image_close i p hp, C.radius_pos, C.radius_lt]
  have hE := ((e.smooth p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hT := ((endTime_contDiffAt d i (e.mapsTo_surface hp) hdist).differentiableAt
    (by simp)).hasFDerivAt
  have hc := hT.comp_hasFDerivWithinAt p hE
  have hs := (hc.congr' (fun q hq ↦ (endTime_chart C i hq).symm) hp).fderivWithin
    (uniqueDiffOn_endHalfStrip _ p hp)
  have hD : fderivWithin ℝ (Prod.snd : (ℝ × ℝ) → ℝ) U p =
      ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_endHalfStrip _ p hp)
  rw [hD] at hs
  exact (congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ ↦ A v) hs).symm

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

private def endCovector (P : Fin (n + 1) → StripData form) (r : ℝ) (i : Fin (n + 1))
    (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ :=
  (endBump (d.puncture i) r z * (P i).hamiltonian (endTime d i z, x)) • fderiv ℝ (endTime d i) z

private def oneForm (C : RadialEnds d) (P : Fin (n + 1) → StripData form)
    (z : ℂ) (x : M) : ℂ →L[ℝ] ℝ := ∑ i, endCovector (d := d) P C.radius i z x

private theorem endCovector_smooth (C : RadialEnds d) (P : Fin (n + 1) → StripData form)
    (i : Fin (n + 1)) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ endCovector (d := d) P C.radius i p.1 p.2 v) (d.surface ×ˢ univ) := by
  intro p hp
  by_cases hnear : dist p.1 (d.puncture i) ≤ 3 * C.radius
  · have ht := endTime_contDiffAt d i hp.1 (hnear.trans_lt C.radius_lt)
    have hT : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
        (fun q : ℂ × M ↦ endTime d i q.1) p := ht.contMDiffAt.comp p contMDiffAt_fst
    have hH := (P i).hamiltonian.contMDiff.contMDiffAt.comp p (hT.prodMk contMDiffAt_snd)
    have hB : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
        (fun q : ℂ × M ↦ endBump (d.puncture i) C.radius q.1) p :=
      (endBump_contDiff (d.puncture i) C.radius).contDiffAt.contMDiffAt.comp p contMDiffAt_fst
    have hD : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
        (fun q : ℂ × M ↦ fderiv ℝ (endTime d i) q.1 v) p :=
      (((ht.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).contMDiffAt).comp p
        contMDiffAt_fst
    refine ((hB.mul hH).mul hD).contMDiffWithinAt.congr_of_mem (fun q _ ↦ ?_) hp
    simp [endCovector, smul_eq_mul, Function.comp_def]
  · let W : Set (ℂ × M) := {q | 3 * C.radius < dist q.1 (d.puncture i)}
    have hW : IsOpen W := isOpen_lt continuous_const (continuous_fst.dist continuous_const)
    have hpW : p ∈ W := lt_of_not_ge hnear
    have h0 : ContMDiffAt (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
        (fun q : ℂ × M ↦ endCovector (d := d) P C.radius i q.1 q.2 v) p := by
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hpW] with q hq
      have hq' : 3 * C.radius < dist q.1 (d.puncture i) := hq
      simp [endCovector, endBump_zero C.radius_pos hq'.le]
    exact h0.contMDiffWithinAt

private theorem oneForm_smooth (C : RadialEnds d) (P : Fin (n + 1) → StripData form) (v : ℂ) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞
      (fun p : ℂ × M ↦ oneForm C P p.1 p.2 v) (d.surface ×ˢ univ) := by
  simp only [oneForm, sum_apply]
  exact contMDiffOn_finsetSum fun i _ ↦ endCovector_smooth C P i v

/-- Actual polygon perturbations extending the end Hamiltonians with a common target structure. -/
def polygonData (C : RadialEnds d) (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) : PolygonData d form where
  hamiltonianReal z x := oneForm C P z x 1
  hamiltonianImag z x := oneForm C P z x Complex.I
  smoothReal := oneForm_smooth C P 1
  smoothImag := oneForm_smooth C P Complex.I
  complexStructure := fun _ ↦ J
  smoothStructure := J.toEndomorphism.contMDiff.comp_contMDiffOn contMDiffOn_snd
  compatible _ _ := hJ
  endChart := C.chart
  separatedEnds := C.disjoint

@[simp] theorem polygonData_endChart (C : RadialEnds d) (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (i : Fin (n + 1)) :
    (polygonData C P J hJ).endChart i = C.chart i := by
  unfold polygonData
  rfl

@[simp] theorem polygonData_complexStructure (C : RadialEnds d) (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (z : ℂ) :
    (polygonData C P J hJ).complexStructure z = J := by
  unfold polygonData
  rfl

private theorem polygonData_eval (C : RadialEnds d) (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J) (z v : ℂ) (x : M) :
    v.re * (polygonData C P J hJ).hamiltonianReal z x +
      v.im * (polygonData C P J hJ).hamiltonianImag z x = oneForm C P z x v := by
  let A := oneForm C P z x
  have hv : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    apply Complex.ext <;> simp [Complex.real_smul]
  change v.re * A 1 + v.im * A Complex.I = A v
  calc
    _ = A (v.re • (1 : ℂ) + v.im • Complex.I) := by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    _ = _ := congrArg A hv

/-- The constructed one-form pulls back to exactly `H(t) dt` on every selected closed end. -/
theorem polygonData_matchesEnds (C : RadialEnds d) (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (hP : ∀ i t x, (P i).complexStructure.tangentEndomorphism (t, x) = J.toEndomorphism x)
    (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (x : M) :
    let aux := polygonData C P J hJ
    let e := aux.endChart i
    let U := endHalfStrip (decide (i = 0))
    (∀ v : ℝ × ℝ,
      let w := fderivWithin ℝ e.toFun U p v
      w.re * aux.hamiltonianReal (e.toFun p) x +
        w.im * aux.hamiltonianImag (e.toFun p) x = v.2 * (P i).hamiltonian (p.2, x)) ∧
    (aux.complexStructure (e.toFun p)).toEndomorphism x =
      (P i).complexStructure.tangentEndomorphism (p.2, x) := by
  dsimp only
  rw [polygonData_endChart, polygonData_complexStructure]
  refine ⟨fun v ↦ ?_, (hP i p.2 x).symm⟩
  let z := (C.chart i).toFun p
  let q := fderivWithin ℝ (C.chart i).toFun (endHalfStrip (decide (i = 0))) p v
  rw [polygonData_eval]
  change oneForm C P z x q = _
  have hclose : dist z (d.puncture i) ≤ 2 * C.radius := C.image_close i p hp
  have hrest (j : Fin (n + 1)) (hji : j ≠ i) : 3 * C.radius ≤ dist z (d.puncture j) := by
    have h := dist_triangle (d.puncture i) z (d.puncture j)
    rw [dist_comm (d.puncture i) z] at h
    linarith [C.centres_separated i j hji.symm]
  simp only [oneForm, sum_apply]
  rw [Finset.sum_eq_single i]
  · change (endBump (d.puncture i) C.radius z * (P i).hamiltonian (endTime d i z, x)) *
      fderiv ℝ (endTime d i) z q = _
    rw [endBump_one C.radius_pos hclose, one_mul, endTime_chart C i hp,
      endTime_differential_chart C i hp v, mul_comm]
  · intro j _ hji
    simp [endCovector, endBump_zero C.radius_pos (hrest j hji)]
  · simp

/-- The resulting one-form vanishes on the boundary tangent of every polygon side. -/
theorem polygonData_zeroBoundary (C : RadialEnds d) (P : Fin (n + 1) → StripData form)
    (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (i : Fin (n + 1)) {z : ℂ} (hz : z ∈ d.side i) (x : M) :
    (Complex.I * z).re * (polygonData C P J hJ).hamiltonianReal z x +
      (Complex.I * z).im * (polygonData C P J hJ).hamiltonianImag z x = 0 := by
  have hsurf := d.side_subset_surface i hz
  have hboundary : z ∈ discBoundary := by
    obtain ⟨t, _, rfl⟩ := hz
    exact mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I t)
  rw [polygonData_eval]
  simp only [oneForm, sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hnear : dist z (d.puncture j) ≤ 3 * C.radius
  · simp [endCovector, endTime_tangent d j hsurf hboundary (hnear.trans_lt C.radius_lt)]
  · simp [endCovector, endBump_zero C.radius_pos (le_of_not_ge hnear)]

end JainFirst.Floer.StableEndHamiltonians
