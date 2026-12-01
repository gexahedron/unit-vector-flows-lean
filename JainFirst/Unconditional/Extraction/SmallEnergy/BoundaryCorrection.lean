module

public import JainFirst.Unconditional.Extraction.SmallEnergy.OneFormShear
public import JainFirst.Unconditional.Extraction.SmallEnergy.FamilyCalculus
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Family
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.FDeriv.WithLp

/-!
# Small energy, boundary: corrected graph structures of a convergent family near an edge point

Let `J p` and `B p` (`p : OnePoint ℕ`) be domain-dependent structures and Hamiltonian one-forms
on `ℂ × V`, converging as `p → ∞` in `C²` and `C³`. At a point `q₀` of the real source axis the
boundary-fixing corrections `Φ_p(z, x) = (z, x - (im z) B_p(z, x)(i))` have the normal shear as
derivative, so by the inverse function theorem for convergent families
(`TauCeti.exists_openPartialHomeomorph_tendstoContDiffAt_symm`) they have local inverses `e_p`
on one common window, converging in `C³`. The corrected graph structures
`G_p = e_p.symm.pullbackEnd (graphStructure J_p B_p)` (`JainFirst.Unconditional.Extraction.
SmallEnergy.oneFormCorrected_real`) then converge in `C²` on a fixed neighbourhood `T` of `q₀`,
so their derivatives through order two are bounded on a closed ball about `q₀` by one constant
for all members near `∞` (`exists_correctedGraph_window`).

This is the coordinate form of the uniformity in McDuff–Salamon, *J-holomorphic curves*, 2nd ed.,
Remark 4.3.2 for the graph structure of §8.1 with its totally real boundary `ℝ × L`: the
constants of the boundary mean-value inequality depend on `C²` bounds of the adapted structure,
which costs one derivative of the one-form (the correction is built from `B`).
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function Metric Set Topology TauCeti
open scoped ContDiff InnerProductSpace OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

open JainFirst.StripCompactness

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The boundary-fixing correction of the graph of a one-form `B`. -/
abbrev oneFormCorrection (B : ℂ × V → ℂ →L[ℝ] V) : WithLp 2 (ℂ × V) → WithLp 2 (ℂ × V) :=
  normalGraphCorrection fun r ↦ B r I

/-- The correction as a composite of a fixed smooth map with the pair `(q, B(q)(i))`. -/
def correctionCore (q : WithLp 2 (ℂ × V) × V) : WithLp 2 (ℂ × V) :=
  WithLp.toLp 2 (q.1.fst, q.1.snd - q.1.fst.im • q.2)

theorem contDiff_correctionCore : ContDiff ℝ ⊤ (correctionCore (V := V)) := by
  unfold correctionCore
  apply WithLp.contDiff_toLp.comp
  exact (contDiff_fst.comp (WithLp.contDiff_ofLp.comp contDiff_fst)).prodMk
    ((contDiff_snd.comp (WithLp.contDiff_ofLp.comp contDiff_fst)).sub
      ((Complex.imCLM.contDiff.comp (contDiff_fst.comp
        (WithLp.contDiff_ofLp.comp contDiff_fst))).smul contDiff_snd))

theorem oneFormCorrection_eq (B : ℂ × V → ℂ →L[ℝ] V) :
    oneFormCorrection B = correctionCore ∘ fun q ↦ (q, B q.ofLp I) := rfl

/-- The correction is as regular as the one-form. -/
theorem contDiffOn_oneFormCorrection {n : ℕ} {B : ℂ × V → ℂ →L[ℝ] V} {W : Set (ℂ × V)}
    (hB : ContDiffOn ℝ n B W) :
    ContDiffOn ℝ n (oneFormCorrection B) (WithLp.ofLp ⁻¹' W) := by
  rw [oneFormCorrection_eq]
  have hX : ContDiffOn ℝ n (fun q : WithLp 2 (ℂ × V) ↦ B q.ofLp I) (WithLp.ofLp ⁻¹' W) :=
    (hB.comp WithLp.contDiff_ofLp.contDiffOn (mapsTo_preimage _ _)).clm_apply contDiffOn_const
  exact ((contDiff_correctionCore (V := V)).of_le le_top).comp_contDiffOn
    (contDiffOn_id.prodMk hX)

/-- The corrections of a convergent family of one-forms converge. -/
theorem tendstoContDiffAt_oneFormCorrection {n : ℕ} {B : OnePoint ℕ → ℂ × V → ℂ →L[ℝ] V}
    {W : Set (ℂ × V)} (hW : IsOpen W) (hB : ∀ p, ContDiffOn ℝ n (B p) W)
    {q : WithLp 2 (ℂ × V)} (hq : q.ofLp ∈ W)
    (hBc : TendstoContDiffAt ℝ n (fun m : ℕ ↦ B m) (B ∞) atTop q.ofLp) :
    TendstoContDiffAt ℝ n (fun m : ℕ ↦ oneFormCorrection (B m)) (oneFormCorrection (B ∞))
      atTop q := by
  have hs : IsOpen (WithLp.ofLp ⁻¹' W : Set (WithLp 2 (ℂ × V))) :=
    hW.preimage (WithLp.prod_continuous_ofLp 2 ℂ V)
  have hX : ∀ p, ContDiffOn ℝ n (fun r : WithLp 2 (ℂ × V) ↦ B p r.ofLp I)
      (WithLp.ofLp ⁻¹' W) := fun p ↦
    ((hB p).comp WithLp.contDiff_ofLp.contDiffOn (mapsTo_preimage _ _)).clm_apply
      contDiffOn_const
  -- Convergence of `r ↦ B_m(r) i`.
  have hofl : ContDiff ℝ n (WithLp.ofLp : WithLp 2 (ℂ × V) → ℂ × V) :=
    WithLp.contDiff_ofLp.of_le le_top
  have hev : ∀ᶠ y : ℕ × WithLp 2 (ℂ × V) in atTop ×ˢ 𝓝 q, ContDiffAt ℝ n (B y.1) y.2.ofLp := by
    filter_upwards [tendsto_snd (hs.mem_nhds hq)] with y hy
    exact (hB y.1).contDiffAt (hW.mem_nhds hy)
  have hcomp : TendstoContDiffAt ℝ n (fun m : ℕ ↦ B m ∘ WithLp.ofLp) (B ∞ ∘ WithLp.ofLp)
      atTop q :=
    hBc.comp (f := fun _ : ℕ ↦ (WithLp.ofLp : WithLp 2 (ℂ × V) → ℂ × V))
      hofl.contDiffAt.tendstoContDiffAt_const hev (Eventually.of_forall fun _ ↦ hofl.contDiffAt)
      ((hB ∞).contDiffAt (hW.mem_nhds hq)) hofl.contDiffAt
  have happ : ContDiff ℝ n (fun A : ℂ →L[ℝ] V ↦ A I) :=
    (contDiff_id.clm_apply contDiff_const).of_le le_top
  have hXc : TendstoContDiffAt ℝ n (fun m : ℕ ↦ fun r : WithLp 2 (ℂ × V) ↦ B m r.ofLp I)
      (fun r ↦ B ∞ r.ofLp I) atTop q :=
    TendstoContDiffAt.comp (g := fun _ : ℕ ↦ fun A : ℂ →L[ℝ] V ↦ A I)
      happ.contDiffAt.tendstoContDiffAt_const hcomp
      (Eventually.of_forall fun _ ↦ happ.contDiffAt)
      (hev.mono fun y hy ↦ hy.comp y.2 hofl.contDiffAt) happ.contDiffAt
      (((hB ∞).contDiffAt (hW.mem_nhds hq)).comp q hofl.contDiffAt)
  have hXd : ∀ᶠ y : ℕ × WithLp 2 (ℂ × V) in atTop ×ˢ 𝓝 q,
      ContDiffAt ℝ n (fun r : WithLp 2 (ℂ × V) ↦ B y.1 r.ofLp I) y.2 := by
    filter_upwards [tendsto_snd (hs.mem_nhds hq)] with y hy
    exact (hX y.1).contDiffAt (hs.mem_nhds hy)
  have hpair := (contDiffAt_id.tendstoContDiffAt_const (l := atTop)).prodMk hXc
    (Eventually.of_forall fun _ ↦ contDiffAt_id) hXd contDiffAt_id
    ((hX ∞).contDiffAt (hs.mem_nhds hq))
  have hcore : ContDiff ℝ n (correctionCore (V := V)) :=
    (contDiff_correctionCore (V := V)).of_le le_top
  exact TendstoContDiffAt.comp (g := fun _ : ℕ ↦ correctionCore)
    hcore.contDiffAt.tendstoContDiffAt_const hpair
    (Eventually.of_forall fun _ ↦ hcore.contDiffAt)
    (hXd.mono fun y hy ↦ contDiffAt_id.prodMk hy) hcore.contDiffAt
    (contDiffAt_id.prodMk ((hX ∞).contDiffAt (hs.mem_nhds hq)))

section Window

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The graph structure of `J`, `B` pushed forward by a local inverse `e` of the correction. -/
abbrev correctedGraph (e : OpenPartialHomeomorph (WithLp 2 (ℂ × V)) (WithLp 2 (ℂ × V)))
    (J : ℂ × V → V →L[ℝ] V) (B : ℂ × V → ℂ →L[ℝ] V) :
    WithLp 2 (ℂ × V) → WithLp 2 (ℂ × V) →L[ℝ] WithLp 2 (ℂ × V) :=
  e.symm.pullbackEnd (TauCeti.Floer.graphStructure J B)

/-- **Corrected graph structures of a convergent family near an edge point.** Let `J p`, `B p`
be `C²`, `C³` on an open `W ⊆ ℂ × V` and converge there in `C²`, `C³`. At a point `q₀` over the
real axis there are local inverses `e p` of the corrections `Φ_p` with one source window
`closedBall q₀ ε`, one target neighbourhood `T ⊇ closedBall q₀ ρ`, and constants `A`, `Λ` such
that, for every member near `∞`, the corrected structure is `C²` on `T` with derivatives through
order two bounded by `A` on `closedBall q₀ ρ`, `Φ_p` sends `closedBall q₀ ε` into `ball q₀ ρ`, and
`‖DΦ_p‖`, `‖De_p⁻¹‖ ≤ Λ` on these balls. -/
theorem exists_correctedGraph_window
    {J : OnePoint ℕ → ℂ × V → V →L[ℝ] V} {B : OnePoint ℕ → ℂ × V → ℂ →L[ℝ] V}
    {W : Set (ℂ × V)} (hW : IsOpen W)
    (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W) (hB : ∀ p, ContDiffOn ℝ 3 (B p) W)
    (hJc : ∀ q ∈ W, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ J m) (J ∞) atTop q)
    (hBc : ∀ q ∈ W, TendstoContDiffAt ℝ 3 (fun m : ℕ ↦ B m) (B ∞) atTop q)
    {q₀ : WithLp 2 (ℂ × V)} (hq₀ : q₀.ofLp ∈ W) (hq₀r : q₀.fst.im = 0) :
    ∃ (e : OnePoint ℕ → OpenPartialHomeomorph (WithLp 2 (ℂ × V)) (WithLp 2 (ℂ × V)))
      (T : Set (WithLp 2 (ℂ × V))) (ε ρ A Λ : ℝ),
      IsOpen T ∧ 0 < ε ∧ 0 < ρ ∧ 0 ≤ A ∧ 0 ≤ Λ ∧ closedBall q₀ ρ ⊆ T ∧
      closedBall q₀ ε ⊆ WithLp.ofLp ⁻¹' W ∧
      ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
        ⇑(e p) = oneFormCorrection (B p) ∧ closedBall q₀ ε ⊆ (e p).source ∧
        T ⊆ (e p).target ∧ MapsTo (e p) (closedBall q₀ ε) (ball q₀ ρ) ∧
        ContDiffOn ℝ 3 (e p) (e p).source ∧ ContDiffOn ℝ 3 (e p).symm (e p).target ∧
        (e p).source ⊆ WithLp.ofLp ⁻¹' W ∧
        ContDiffOn ℝ 2 (correctedGraph (e p) (J p) (B p)) T ∧
        (∀ y ∈ closedBall q₀ ρ, ∀ k ≤ 2,
          ‖iteratedFDeriv ℝ k (correctedGraph (e p) (J p) (B p)) y‖ ≤ A) ∧
        (∀ y ∈ closedBall q₀ ε, ‖fderiv ℝ (e p) y‖ ≤ Λ) ∧
        (∀ y ∈ closedBall q₀ ρ, ‖fderiv ℝ (e p).symm y‖ ≤ Λ) := by
  classical
  set s : Set (WithLp 2 (ℂ × V)) := WithLp.ofLp ⁻¹' W with hs_def
  have hs : IsOpen s := hW.preimage (WithLp.prod_continuous_ofLp 2 ℂ V)
  set Φ : OnePoint ℕ → WithLp 2 (ℂ × V) → WithLp 2 (ℂ × V) := fun p ↦ oneFormCorrection (B p)
    with hΦ_def
  have hΦ : ∀ p, ContDiffOn ℝ 3 (Φ p) s := fun p ↦ contDiffOn_oneFormCorrection (hB p)
  have hΦc : ∀ q ∈ s, TendstoContDiffAt ℝ 3 (fun m : ℕ ↦ Φ m) (Φ ∞) atTop q := fun q hq ↦
    tendstoContDiffAt_oneFormCorrection hW hB hq (hBc _ hq)
  have hXd : DifferentiableAt ℝ (fun r : ℂ × V ↦ B ∞ r I) q₀.ofLp :=
    (((hB ∞).contDiffAt (hW.mem_nhds hq₀)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hder := hasFDerivAt_normalGraphCorrection hXd hq₀r
  have hinv : (fderiv ℝ (Φ ∞) q₀).IsInvertible := by
    rw [show Φ ∞ = normalGraphCorrection (fun r ↦ B ∞ r I) from rfl, hder.fderiv]
    exact ⟨normalGraphShear (B ∞ q₀.ofLp I), rfl⟩
  have hΦq₀ : Φ ∞ q₀ = q₀ := normalGraphCorrection_eq_self hq₀r
  obtain ⟨e₀, e', T, hT, hq₀T, he₀, hq₀e₀, he₀s, hTe₀, he₀sc, hev, hlim⟩ :=
    TauCeti.exists_openPartialHomeomorph_tendstoContDiffAt_symm (l := atTop) (n := 3)
      (Φ := fun m : ℕ ↦ Φ m) hs hq₀
      (by norm_num) (Eventually.of_forall fun m ↦ hΦ m) (hΦ ∞) hΦc hinv
  rw [hΦq₀] at hq₀T
  set e : OnePoint ℕ → OpenPartialHomeomorph (WithLp 2 (ℂ × V)) (WithLp 2 (ℂ × V)) :=
    fun p ↦ p.elim e₀ e' with he_def
  have he_infty : e ∞ = e₀ := rfl
  have he_coe (m : ℕ) : e m = e' m := rfl
  have hevP : ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), ⇑(e p) = Φ p ∧ (e p).source = e₀.source ∧
      T ⊆ (e p).target ∧ ContDiffOn ℝ 3 (e p).symm (e p).target :=
    eventually_nhds_infty_iff.2 ⟨⟨he₀, rfl, hTe₀, he₀sc⟩, hev⟩
  -- The corrected structures as explicit pushforwards.
  set Gr : OnePoint ℕ → WithLp 2 (ℂ × V) → WithLp 2 (ℂ × V) →L[ℝ] WithLp 2 (ℂ × V) :=
    fun p ↦ TauCeti.Floer.graphStructure (J p) (B p) with hGr_def
  have hGr : ∀ p, ContDiffOn ℝ 2 (Gr p) s := fun p ↦
    TauCeti.Floer.contDiffOn_graphStructure (hJ p) ((hB p).of_le (by norm_num))
  have hGrc : ∀ q ∈ s, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ Gr m) (Gr ∞) atTop q := fun q hq ↦
    tendstoContDiffAt_graphStructure hW hJ (fun p ↦ (hB p).of_le (by norm_num)) hq (hJc _ hq)
      ((hBc _ hq).of_le (by norm_num))
  have hexp : ∀ p, ⇑(e p) = Φ p → ∀ y,
      correctedGraph (e p) (J p) (B p) y =
        (fderiv ℝ (Φ p) ((e p).symm y)).comp ((Gr p ((e p).symm y)).comp
          (fderiv ℝ (e p).symm y)) := by
    intro p hp y
    rw [correctedGraph, OpenPartialHomeomorph.pullbackEnd_def, OpenPartialHomeomorph.symm_symm,
      hp]
  -- Regularity of the corrected structures on `T`.
  have hsrc : ∀ p, (e p).source = e₀.source → ⇑(e p) = Φ p →
      ContDiffOn ℝ 3 (e p) (e p).source := fun p hps hpΦ ↦ by
    rw [hpΦ, hps]; exact (hΦ p).mono he₀s
  have hGreg : ∀ p, ⇑(e p) = Φ p → (e p).source = e₀.source → T ⊆ (e p).target →
      ContDiffOn ℝ 3 (e p).symm (e p).target →
      ContDiffOn ℝ 2 (correctedGraph (e p) (J p) (B p)) T := by
    intro p hpΦ hps hpT hpsc
    refine (e p).symm.contDiffOn_pullbackEnd_of_mapsTo (ℓ := 3) hpT hpsc ?_ (hGr p) ?_
      (by norm_num)
    · simpa only [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target] using
        hsrc p hps hpΦ
    · intro y hy
      have h := (e p).map_target (hpT hy)
      rw [hps] at h
      exact he₀s h
  have hGinf : ContDiffOn ℝ 2 (correctedGraph (e ∞) (J ∞) (B ∞)) T :=
    hGreg ∞ he₀ rfl hTe₀ he₀sc
  -- Convergence of the corrected structures on `T`.
  have hGc : ∀ y ∈ T, TendstoContDiffAt ℝ 2
      (fun m : ℕ ↦ correctedGraph (e m) (J m) (B m)) (correctedGraph (e ∞) (J ∞) (B ∞))
      atTop y := by
    intro y hy
    have hψs : e₀.symm y ∈ s := he₀s (e₀.map_target (hTe₀ hy))
    have h := tendstoContDiffAt_pushforward (n := 2) (l := atTop) (Φ := fun m : ℕ ↦ Φ m)
      (Φ₀ := Φ ∞) (ψ := fun m ↦ ⇑(e' m).symm) (ψ₀ := e₀.symm) (G := fun m : ℕ ↦ Gr m)
      (G₀ := Gr ∞) hs hT hy hψs (Eventually.of_forall fun m ↦ hΦ m) (hΦ ∞)
      (Eventually.of_forall fun m ↦ hGr m) (hGr ∞)
      (hev.mono fun m hm ↦ hm.2.2.2.mono hm.2.2.1) (he₀sc.mono hTe₀)
      (hΦc _ hψs) (hGrc _ hψs) (hlim y hy)
    refine h.congr_of_eqOn (hT.mem_nhds hy) ?_ ?_
    · filter_upwards [hev] with m hm w _
      exact (hexp m hm.1 w).symm
    · intro w _
      exact (hexp ∞ he₀ w).symm
  -- A closed ball inside `T`.
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 hT q₀ hq₀T
  set ρ := r / 2 with hρ_def
  have hρ : 0 < ρ := half_pos hr
  have hρT : closedBall q₀ ρ ⊆ T := (closedBall_subset_ball (half_lt_self hr)).trans hrT
  obtain ⟨A, hA0, hA⟩ := exists_eventually_bound_iteratedFDeriv (n := 2)
    (f := fun p ↦ correctedGraph (e p) (J p) (B p)) (isCompact_closedBall q₀ ρ)
    (fun y hy ↦ hGinf.contDiffAt (hT.mem_nhds (hρT hy))) (fun y hy ↦ hGc y (hρT hy))
  -- Bounds for the inverses.
  obtain ⟨Λ₂, hΛ₂0, hΛ₂⟩ := exists_eventually_bound_iteratedFDeriv (n := 1)
    (f := fun p ↦ ⇑(e p).symm) (isCompact_closedBall q₀ ρ)
    (fun y hy ↦ ((he₀sc.contDiffAt (e₀.open_target.mem_nhds (hTe₀ (hρT hy)))).of_le
      (by norm_num)))
    (fun y hy ↦ (hlim y (hρT hy)).of_le (by norm_num))
  -- A source window.
  obtain ⟨t, ht, hq₀t, htm⟩ := (hΦc q₀ (he₀s hq₀e₀)).exists_isOpen_eventually_mapsTo
    (s := ball q₀ ρ) (by rw [hΦq₀]; exact ball_mem_nhds q₀ hρ)
  have hcontinf : ContinuousAt (Φ ∞) q₀ :=
    (hΦ ∞).continuousOn.continuousAt (hs.mem_nhds (he₀s hq₀e₀))
  have hpre : Φ ∞ ⁻¹' ball q₀ ρ ∈ 𝓝 q₀ :=
    hcontinf.preimage_mem_nhds (by rw [hΦq₀]; exact ball_mem_nhds q₀ hρ)
  obtain ⟨ε₀, hε₀, hε₀b⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem (ht.mem_nhds hq₀t) hpre) (e₀.open_source.mem_nhds hq₀e₀))
  set ε := ε₀ / 2 with hε_def
  have hε : 0 < ε := half_pos hε₀
  have hεb : closedBall q₀ ε ⊆ ball q₀ ε₀ := closedBall_subset_ball (half_lt_self hε₀)
  have hεsrc : closedBall q₀ ε ⊆ e₀.source := fun y hy ↦ (hε₀b (hεb hy)).2
  have hεs : closedBall q₀ ε ⊆ s := hεsrc.trans he₀s
  obtain ⟨Λ₁, hΛ₁0, hΛ₁⟩ := exists_eventually_bound_iteratedFDeriv (n := 1)
    (f := Φ) (isCompact_closedBall q₀ ε)
    (fun y hy ↦ ((hΦ ∞).contDiffAt (hs.mem_nhds (hεs hy))).of_le (by norm_num))
    (fun y hy ↦ (hΦc y (hεs hy)).of_le (by norm_num))
  have hmaps : ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ), MapsTo (Φ p) (closedBall q₀ ε) (ball q₀ ρ) := by
    refine eventually_nhds_infty_iff.2 ⟨fun y hy ↦ (hε₀b (hεb hy)).1.2, ?_⟩
    filter_upwards [htm] with m hm y hy
    exact hm (hε₀b (hεb hy)).1.1
  refine ⟨e, T, ε, ρ, A, max Λ₁ Λ₂, hT, hε, hρ, hA0, le_max_of_le_left hΛ₁0, hρT, hεs, ?_⟩
  filter_upwards [hevP, hA, hΛ₁, hΛ₂, hmaps] with p hp hpA hp₁ hp₂ hpm
  obtain ⟨hpΦ, hps, hpT, hpsc⟩ := hp
  refine ⟨hpΦ, hps ▸ hεsrc, hpT, hpΦ ▸ hpm, hsrc p hps hpΦ, hpsc, hps ▸ he₀s,
    hGreg p hpΦ hps hpT hpsc, hpA, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [hpΦ, ← norm_iteratedFDeriv_one]
    exact (hp₁ y hy 1 le_rfl).trans (le_max_left _ _)
  · rw [← norm_iteratedFDeriv_one]
    exact (hp₂ y hy 1 le_rfl).trans (le_max_right _ _)

end Window

end JainFirst.Unconditional.Extraction.SmallEnergy
