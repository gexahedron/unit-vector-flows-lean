module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryEuclidean
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Small energy, boundary: transport of the edge estimate through a fixed chart transition

The boundary mean-value inequality near an edge point (`exists_local_boundary_meanValue`,
McDuff–Salamon Lemma 4.3.1 (ii), §8.1, Remark 4.3.2) needs the Lagrangian to be linear and the
structure to be adapted to it. In a coordinate chart of the target the Lagrangian is a
submanifold, and the adapted coordinates (McDuff–Salamon Exercise B.4.10, TauCeti's
`TauCeti.exists_adaptedChart`) differ from the chart by a fixed smooth diffeomorphism `S` of
open sets of normed spaces. This file transports the estimate along `S`: a solution `w` in the
chart coordinates becomes `S⁻¹ ∘ w`, which solves the equation for the transported structure
`S.pullbackEnd J` and one-form `DS⁻¹ ∘ B`; the graph energies of `w` and `S⁻¹ ∘ w` are comparable
on a compact window (`exists_local_boundary_meanValue_transport`).
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Real Set Topology TauCeti
open scoped ContDiff InnerProductSpace OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Defs

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The structure transported along `S`, in the source coordinates of `S`. -/
def transportStructure (S : OpenPartialHomeomorph G E) (J : ℂ × E → E →L[ℝ] E) (q : ℂ × G) :
    G →L[ℝ] G :=
  (fderiv ℝ S.symm (S q.2)).comp ((J (q.1, S q.2)).comp (fderiv ℝ S q.2))

/-- The one-form transported along `S`. -/
def transportOneForm (S : OpenPartialHomeomorph G E) (B : ℂ × E → ℂ →L[ℝ] E) (q : ℂ × G) :
    ℂ →L[ℝ] G :=
  (fderiv ℝ S.symm (S q.2)).comp (B (q.1, S q.2))

/-- The transported structure is the pullback of the structure frozen at the source point. -/
theorem transportStructure_eq_pullbackEnd (S : OpenPartialHomeomorph G E)
    (J : ℂ × E → E →L[ℝ] E) (q : ℂ × G) :
    transportStructure S J q = S.pullbackEnd (fun y ↦ J (q.1, y)) q.2 := by
  rw [OpenPartialHomeomorph.pullbackEnd_def]
  rfl

variable {S : OpenPartialHomeomorph G E}

/-- The domain of the transported data. -/
def transportDomain (S : OpenPartialHomeomorph G E) (W : Set (ℂ × E)) : Set (ℂ × G) :=
  {q | q.2 ∈ S.source ∧ (q.1, S q.2) ∈ W}

theorem isOpen_transportDomain {W : Set (ℂ × E)} (hW : IsOpen W)
    (hS : ContDiffOn ℝ (⊤ : ℕ∞) S S.source) : IsOpen (transportDomain S W) := by
  have hc : ContinuousOn (fun q : ℂ × G ↦ (q.1, S q.2)) {q | q.2 ∈ S.source} :=
    continuousOn_fst.prodMk (hS.continuousOn.comp continuousOn_snd fun _ hq ↦ hq)
  exact hc.isOpen_inter_preimage (S.open_source.preimage continuous_snd) hW

theorem contDiffOn_transport_maps (hS : ContDiffOn ℝ (⊤ : ℕ∞) S S.source)
    (hSs : ContDiffOn ℝ (⊤ : ℕ∞) S.symm S.target) {n : ℕ} :
    ContDiffOn ℝ n (fun q : ℂ × G ↦ (q.1, S q.2)) {q | q.2 ∈ S.source} ∧
    ContDiffOn ℝ n (fun q : ℂ × G ↦ fderiv ℝ S.symm (S q.2)) {q | q.2 ∈ S.source} ∧
    ContDiffOn ℝ n (fun q : ℂ × G ↦ fderiv ℝ S q.2) {q | q.2 ∈ S.source} := by
  have hn : ((n : ℕ) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast (ENat.natCast_lt_top (n + 1)).le
  have hsnd : MapsTo (Prod.snd : ℂ × G → G) {q | q.2 ∈ S.source} S.source := fun _ hq ↦ hq
  have hS' : ContDiffOn ℝ n (fun q : ℂ × G ↦ S q.2) {q | q.2 ∈ S.source} :=
    (hS.of_le (by exact_mod_cast le_top)).comp contDiffOn_snd hsnd
  refine ⟨contDiffOn_fst.prodMk hS', ?_, ?_⟩
  · exact (hSs.fderiv_of_isOpen S.open_target hn).comp hS'
      (fun q hq ↦ S.map_source (hsnd hq))
  · exact (hS.fderiv_of_isOpen S.open_source hn).comp contDiffOn_snd hsnd

/-- The transported structure is as regular as the structure. -/
theorem contDiffOn_transportStructure (hS : ContDiffOn ℝ (⊤ : ℕ∞) S S.source)
    (hSs : ContDiffOn ℝ (⊤ : ℕ∞) S.symm S.target) {n : ℕ} {J : ℂ × E → E →L[ℝ] E} {W : Set (ℂ × E)}
    (hJ : ContDiffOn ℝ n J W) :
    ContDiffOn ℝ n (transportStructure S J) (transportDomain S W) := by
  obtain ⟨hσ, hM₁, hM₂⟩ := contDiffOn_transport_maps (n := n) hS hSs
  have hsub : transportDomain S W ⊆ {q | q.2 ∈ S.source} := fun _ hq ↦ hq.1
  exact (hM₁.mono hsub).clm_comp (((hJ.comp (hσ.mono hsub) fun _ hq ↦ hq.2)).clm_comp
    (hM₂.mono hsub))

/-- The transported one-form is as regular as the one-form. -/
theorem contDiffOn_transportOneForm (hS : ContDiffOn ℝ (⊤ : ℕ∞) S S.source)
    (hSs : ContDiffOn ℝ (⊤ : ℕ∞) S.symm S.target) {n : ℕ} {B : ℂ × E → ℂ →L[ℝ] E} {W : Set (ℂ × E)}
    (hB : ContDiffOn ℝ n B W) :
    ContDiffOn ℝ n (transportOneForm S B) (transportDomain S W) := by
  obtain ⟨hσ, hM₁, -⟩ := contDiffOn_transport_maps (n := n) hS hSs
  have hsub : transportDomain S W ⊆ {q | q.2 ∈ S.source} := fun _ hq ↦ hq.1
  exact (hM₁.mono hsub).clm_comp ((hB.comp (hσ.mono hsub) fun _ hq ↦ hq.2))


/-- Composition on the right with the fixed transition `(z, v) ↦ (z, S v)` preserves
convergence. -/
theorem tendstoContDiffAt_comp_transport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hS : ContDiffOn ℝ (⊤ : ℕ∞) S S.source) (hSs : ContDiffOn ℝ (⊤ : ℕ∞) S.symm S.target)
    {n : ℕ} {f : OnePoint ℕ → ℂ × E → F} {W : Set (ℂ × E)} (hW : IsOpen W)
    (hf : ∀ p, ContDiffOn ℝ n (f p) W) {q : ℂ × G} (hq : q ∈ transportDomain S W)
    (hc : TendstoContDiffAt ℝ n (fun m : ℕ ↦ f m) (f ∞) atTop (q.1, S q.2)) :
    TendstoContDiffAt ℝ n (fun m : ℕ ↦ fun y : ℂ × G ↦ f m (y.1, S y.2))
      (fun y ↦ f ∞ (y.1, S y.2)) atTop q := by
  obtain ⟨hσ, -, -⟩ := contDiffOn_transport_maps (n := n) hS hSs
  have hO : IsOpen {y : ℂ × G | y.2 ∈ S.source} := S.open_source.preimage continuous_snd
  have hσq : ContDiffAt ℝ n (fun y : ℂ × G ↦ (y.1, S y.2)) q := hσ.contDiffAt (hO.mem_nhds hq.1)
  have hD : IsOpen (transportDomain S W) := isOpen_transportDomain hW hS
  have hev : ∀ᶠ y : ℕ × (ℂ × G) in atTop ×ˢ 𝓝 q, y.2 ∈ transportDomain S W :=
    tendsto_snd (hD.mem_nhds hq)
  exact TendstoContDiffAt.comp (f := fun _ : ℕ ↦ fun y : ℂ × G ↦ (y.1, S y.2)) hc
    hσq.tendstoContDiffAt_const
    (hev.mono fun y hy ↦ (hf y.1).contDiffAt (hW.mem_nhds hy.2))
    (hev.mono fun y hy ↦ hσ.contDiffAt (hO.mem_nhds hy.1))
    ((hf ∞).contDiffAt (hW.mem_nhds hq.2)) hσq

/-- The transported structures of a convergent family converge. -/
theorem tendstoContDiffAt_transportStructure (hS : ContDiffOn ℝ (⊤ : ℕ∞) S S.source)
    (hSs : ContDiffOn ℝ (⊤ : ℕ∞) S.symm S.target) {n : ℕ} {J : OnePoint ℕ → ℂ × E → E →L[ℝ] E}
    {W : Set (ℂ × E)} (hW : IsOpen W) (hJ : ∀ p, ContDiffOn ℝ n (J p) W) {q : ℂ × G}
    (hq : q ∈ transportDomain S W)
    (hc : TendstoContDiffAt ℝ n (fun m : ℕ ↦ J m) (J ∞) atTop (q.1, S q.2)) :
    TendstoContDiffAt ℝ n (fun m : ℕ ↦ transportStructure S (J m))
      (transportStructure S (J ∞)) atTop q := by
  obtain ⟨hσ, hM₁, hM₂⟩ := contDiffOn_transport_maps (n := n) hS hSs
  have hO : IsOpen {y : ℂ × G | y.2 ∈ S.source} := S.open_source.preimage continuous_snd
  have hD : IsOpen (transportDomain S W) := isOpen_transportDomain hW hS
  have hev : ∀ᶠ y : ℕ × (ℂ × G) in atTop ×ˢ 𝓝 q, y.2 ∈ transportDomain S W :=
    tendsto_snd (hD.mem_nhds hq)
  have h1 := tendstoContDiffAt_comp_transport hS hSs hW hJ hq hc
  have hJσ : ∀ p, ContDiffOn ℝ n (fun y : ℂ × G ↦ J p (y.1, S y.2)) (transportDomain S W) :=
    fun p ↦ (hJ p).comp (hσ.mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2
  have hM₁q : ContDiffAt ℝ n (fun y : ℂ × G ↦ fderiv ℝ S.symm (S y.2)) q :=
    hM₁.contDiffAt (hO.mem_nhds hq.1)
  have hM₂q : ContDiffAt ℝ n (fun y : ℂ × G ↦ fderiv ℝ S y.2) q :=
    hM₂.contDiffAt (hO.mem_nhds hq.1)
  have h2 := tendstoContDiffAt_clm_comp' h1 (hM₂q.tendstoContDiffAt_const (l := atTop))
    (hev.mono fun y hy ↦ (hJσ y.1).contDiffAt (hD.mem_nhds hy))
    (hev.mono fun y hy ↦ hM₂.contDiffAt (hO.mem_nhds hy.1))
    ((hJσ ∞).contDiffAt (hD.mem_nhds hq)) hM₂q
  have h3 := tendstoContDiffAt_clm_comp' (hM₁q.tendstoContDiffAt_const (l := atTop)) h2
    (hev.mono fun y hy ↦ hM₁.contDiffAt (hO.mem_nhds hy.1))
    (hev.mono fun y hy ↦ ((hJσ y.1).contDiffAt (hD.mem_nhds hy)).clm_comp
      (hM₂.contDiffAt (hO.mem_nhds hy.1))) hM₁q
    (((hJσ ∞).contDiffAt (hD.mem_nhds hq)).clm_comp hM₂q)
  exact h3

/-- The transported one-forms of a convergent family converge. -/
theorem tendstoContDiffAt_transportOneForm (hS : ContDiffOn ℝ (⊤ : ℕ∞) S S.source)
    (hSs : ContDiffOn ℝ (⊤ : ℕ∞) S.symm S.target) {n : ℕ} {B : OnePoint ℕ → ℂ × E → ℂ →L[ℝ] E}
    {W : Set (ℂ × E)} (hW : IsOpen W) (hB : ∀ p, ContDiffOn ℝ n (B p) W) {q : ℂ × G}
    (hq : q ∈ transportDomain S W)
    (hc : TendstoContDiffAt ℝ n (fun m : ℕ ↦ B m) (B ∞) atTop (q.1, S q.2)) :
    TendstoContDiffAt ℝ n (fun m : ℕ ↦ transportOneForm S (B m))
      (transportOneForm S (B ∞)) atTop q := by
  obtain ⟨hσ, hM₁, -⟩ := contDiffOn_transport_maps (n := n) hS hSs
  have hO : IsOpen {y : ℂ × G | y.2 ∈ S.source} := S.open_source.preimage continuous_snd
  have hD : IsOpen (transportDomain S W) := isOpen_transportDomain hW hS
  have hev : ∀ᶠ y : ℕ × (ℂ × G) in atTop ×ˢ 𝓝 q, y.2 ∈ transportDomain S W :=
    tendsto_snd (hD.mem_nhds hq)
  have h1 := tendstoContDiffAt_comp_transport hS hSs hW hB hq hc
  have hBσ : ∀ p, ContDiffOn ℝ n (fun y : ℂ × G ↦ B p (y.1, S y.2)) (transportDomain S W) :=
    fun p ↦ (hB p).comp (hσ.mono fun _ hy ↦ hy.1) fun _ hy ↦ hy.2
  have hM₁q : ContDiffAt ℝ n (fun y : ℂ × G ↦ fderiv ℝ S.symm (S y.2)) q :=
    hM₁.contDiffAt (hO.mem_nhds hq.1)
  exact tendstoContDiffAt_clm_comp' (hM₁q.tendstoContDiffAt_const (l := atTop)) h1
    (hev.mono fun y hy ↦ hM₁.contDiffAt (hO.mem_nhds hy.1))
    (hev.mono fun y hy ↦ (hBσ y.1).contDiffAt (hD.mem_nhds hy)) hM₁q
    ((hBσ ∞).contDiffAt (hD.mem_nhds hq))

end Defs


section HalfDisc

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A map `C¹` on an open half-disc of radius `R` has `∂ₛ` continuous on the closed half-disc of
any smaller radius. -/
theorem continuousOn_fderivWithin_halfDisc {w : ℂ → F} {x : ℂ} {r R : ℝ} (hrR : r < R)
    (hw : ContDiffOn ℝ 1 w ({y : ℂ | 0 ≤ y.im} ∩ ball x R)) :
    ContinuousOn (fun y ↦ fderivWithin ℝ w {y : ℂ | 0 ≤ y.im} y 1)
      ({y : ℂ | 0 ≤ y.im} ∩ closedBall x r) := by
  have hHR : UniqueDiffOn ℝ ({y : ℂ | 0 ≤ y.im} ∩ ball x R) :=
    (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hcsub : {y : ℂ | 0 ≤ y.im} ∩ closedBall x r ⊆ {y : ℂ | 0 ≤ y.im} ∩ ball x R :=
    inter_subset_inter_right _ (closedBall_subset_ball hrR)
  exact (((hw.continuousOn_fderivWithin hHR le_rfl).clm_apply continuousOn_const).mono
    hcsub).congr fun y hy ↦ (congrArg (fun d : ℂ →L[ℝ] F ↦ d 1)
      (fderivWithin_inter (isOpen_ball.mem_nhds (hcsub hy).2))).symm

/-- The graph energy density of a map `C¹` on a larger half-disc is integrable. -/
theorem integrableOn_one_add_sq_halfDisc {w : ℂ → F} {x : ℂ} {r R : ℝ} (hrR : r < R)
    (hw : ContDiffOn ℝ 1 w ({y : ℂ | 0 ≤ y.im} ∩ ball x R)) :
    IntegrableOn (fun y ↦ 1 + ‖fderivWithin ℝ w {y : ℂ | 0 ≤ y.im} y 1‖ ^ 2)
      ({y : ℂ | 0 ≤ y.im} ∩ ball x r) := by
  have hcomp : IsCompact ({y : ℂ | 0 ≤ y.im} ∩ closedBall x r) :=
    (isCompact_closedBall x r).inter_left (isClosed_le continuous_const continuous_im)
  exact ((continuousOn_const.add ((continuousOn_fderivWithin_halfDisc hrR hw).norm.pow 2)
    ).integrableOn_compact hcomp).mono_set (inter_subset_inter_right _ ball_subset_closedBall)

end HalfDisc

section Main

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- **The edge estimate transported along a fixed chart transition.** Let `S : G ⇀ E` be a smooth
open partial homeomorphism with smooth inverse, from adapted coordinates `G` (an inner product
space with the Lagrangian `L`) to chart coordinates `E`. Let `J p`, `B p` be the structures and
one-forms in chart coordinates, `C²`, `C³` on an open `W ⊆ ℂ × E` and converging there; let the
transported structures `S.pullbackEnd J` send `L` into `L⊥` along `L` over the real axis, and
let `B p (·)(1)` vanish over the real axis. Near a point `q₀` over the real axis there are
`ε, δ > 0` and `C ≥ 0` such that, for members near `∞`, every chart solution `w` on a half-disc,
whose adapted graph `(y, S⁻¹ (w y))` stays within `ε` of `q₀` and whose boundary values lie in
`S (L)`, with small graph energy, satisfies `π ρ² (1 + ‖∂ₛw(z)‖²) ≤ C ∫ (1 + ‖∂ₛw‖²)`
(McDuff–Salamon Lemma 4.3.1 (ii), §8.1, Remark 4.3.2; Exercise B.4.10 for the adapted chart). -/
theorem exists_local_boundary_meanValue_transport {L : Submodule ℝ G}
    {S : OpenPartialHomeomorph G E} (hS : ContDiffOn ℝ (⊤ : ℕ∞) S S.source)
    (hSs : ContDiffOn ℝ (⊤ : ℕ∞) S.symm S.target)
    {J : OnePoint ℕ → ℂ × E → E →L[ℝ] E} {B : OnePoint ℕ → ℂ × E → ℂ →L[ℝ] E}
    {W : Set (ℂ × E)} (hW : IsOpen W)
    (hJ : ∀ p, ContDiffOn ℝ 2 (J p) W) (hB : ∀ p, ContDiffOn ℝ 3 (B p) W)
    (hJc : ∀ q ∈ W, TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ J m) (J ∞) atTop q)
    (hBc : ∀ q ∈ W, TendstoContDiffAt ℝ 3 (fun m : ℕ ↦ B m) (B ∞) atTop q)
    (hJL : ∀ p, ∀ q ∈ transportDomain S W, q.1.im = 0 → q.2 ∈ L → ∀ a ∈ L, ∀ b ∈ L,
      ⟪a, transportStructure S (J p) q b⟫_ℝ = 0)
    (hB1 : ∀ p, ∀ q ∈ W, q.1.im = 0 → B p q 1 = 0)
    {q₀ : ℂ × G} (hq₀ : q₀ ∈ transportDomain S W) (hq₀r : q₀.1.im = 0) :
    ∃ ε > 0, ∃ δ > 0, ∃ C ≥ 0, ∀ᶠ p in 𝓝 (∞ : OnePoint ℕ),
      ∀ ⦃w : ℂ → E⦄ ⦃x z : ℂ⦄ ⦃r R ρ : ℝ⦄, x.im = 0 → 0 ≤ z.im → 0 ≤ ρ → r < R →
      ball z ρ ⊆ ball x r →
      ContDiffOn ℝ 3 w ({y : ℂ | 0 ≤ y.im} ∩ ball x R) →
      (∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R,
        fderivWithin ℝ w {y : ℂ | 0 ≤ y.im} y I - B p (y, w y) I =
          J p (y, w y) (fderivWithin ℝ w {y : ℂ | 0 ≤ y.im} y 1 - B p (y, w y) 1)) →
      (∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R, ∀ v, J p (y, w y) (J p (y, w y) v) = -v) →
      (∀ y ∈ {y : ℂ | 0 ≤ y.im} ∩ ball x R, w y ∈ S.target ∧ dist (y, S.symm (w y)) q₀ < ε) →
      (∀ y ∈ ball x R, y.im = 0 → S.symm (w y) ∈ L) →
      ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x r,
        (1 + ‖fderivWithin ℝ w {y : ℂ | 0 ≤ y.im} y 1‖ ^ 2) < δ →
      π * ρ ^ 2 * (1 + ‖fderivWithin ℝ w {y : ℂ | 0 ≤ y.im} z 1‖ ^ 2) ≤
        C * ∫ y in {y : ℂ | 0 ≤ y.im} ∩ ball x r,
          (1 + ‖fderivWithin ℝ w {y : ℂ | 0 ≤ y.im} y 1‖ ^ 2) := by
  have hW' : IsOpen (transportDomain S W) := isOpen_transportDomain hW hS
  obtain ⟨ε₃, hε₃, δ₃, hδ₃, C₃, hC₃, hev₃⟩ := exists_local_boundary_meanValue (L := L)
    (J := fun p ↦ transportStructure S (J p)) (B := fun p ↦ transportOneForm S (B p))
    hW' (fun p ↦ contDiffOn_transportStructure hS hSs (hJ p))
    (fun p ↦ contDiffOn_transportOneForm hS hSs (hB p))
    (fun q hq ↦ tendstoContDiffAt_transportStructure hS hSs hW hJ hq (hJc _ hq.2))
    (fun q hq ↦ tendstoContDiffAt_transportOneForm hS hSs hW hB hq (hBc _ hq.2))
    hJL (fun p q hq hqr ↦ by
      simp only [transportOneForm, ContinuousLinearMap.comp_apply, hB1 p _ hq.2 hqr, map_zero])
    hq₀ hq₀r
  -- A compact window in the source of `S` and bounds for the derivatives.
  obtain ⟨r₂, hr₂, hr₂S⟩ := Metric.isOpen_iff.1 S.open_source q₀.2 hq₀.1
  set K₂ := closedBall q₀.2 (r₂ / 2) with hK₂_def
  have hK₂S : K₂ ⊆ S.source := (closedBall_subset_ball (half_lt_self hr₂)).trans hr₂S
  have hK₂c : IsCompact K₂ := isCompact_closedBall _ _
  have hDS : ContinuousOn (fderiv ℝ S) S.source :=
    hS.continuousOn_fderiv_of_isOpen S.open_source (by exact_mod_cast le_top)
  have hDSs : ContinuousOn (fun v ↦ fderiv ℝ S.symm (S v)) S.source :=
    (hSs.continuousOn_fderiv_of_isOpen S.open_target (by exact_mod_cast le_top)).comp
      hS.continuousOn fun v hv ↦ S.map_source hv
  obtain ⟨Λ₂, hΛ₂⟩ := hK₂c.exists_bound_of_continuousOn (hDS.mono hK₂S)
  obtain ⟨Λ₁, hΛ₁⟩ := hK₂c.exists_bound_of_continuousOn (hDSs.mono hK₂S)
  refine ⟨min ε₃ (r₂ / 2), lt_min hε₃ (half_pos hr₂), δ₃ / (1 + Λ₁ ^ 2), by positivity,
    (1 + Λ₂ ^ 2) * C₃ * (1 + Λ₁ ^ 2), by positivity, ?_⟩
  filter_upwards [hev₃] with p hp
  intro w x z r R ρ hx hz hρ hrR hzρ hw hcr hsq hclose huL hE
  set H : Set ℂ := {y : ℂ | 0 ≤ y.im} with hH_def
  have hHu : UniqueDiffOn ℝ H := uniqueDiffOn_setOfPred_le_im 0
  set w' : ℂ → G := fun y ↦ S.symm (w y) with hw'_def
  have hwt : ∀ y ∈ H ∩ ball x R, w y ∈ S.target := fun y hy ↦ (hclose y hy).1
  have hw'K : ∀ y ∈ H ∩ ball x R, w' y ∈ K₂ := fun y hy ↦ by
    have h := (hclose y hy).2
    rw [Prod.dist_eq] at h
    exact mem_closedBall.2 ((le_max_right _ _).trans_lt (h.trans_le (min_le_right _ _))).le
  have hw'S : ∀ y ∈ H ∩ ball x R, w' y ∈ S.source := fun y hy ↦ hK₂S (hw'K y hy)
  have hSw' : ∀ y ∈ H ∩ ball x R, S (w' y) = w y := fun y hy ↦ S.right_inv (hwt y hy)
  have hw' : ContDiffOn ℝ 3 w' (H ∩ ball x R) :=
    (hSs.of_le (by simp)).comp hw fun y hy ↦ hwt y hy
  have hdw : ∀ y ∈ H ∩ ball x R, DifferentiableWithinAt ℝ w H y := fun y hy ↦
    (differentiableWithinAt_inter (isOpen_ball.mem_nhds hy.2)).1
      ((hw.differentiableOn (by norm_num)) y hy)
  have hDSsd : ∀ y ∈ H ∩ ball x R, DifferentiableAt ℝ S.symm (w y) := fun y hy ↦
    (hSs.contDiffAt (S.open_target.mem_nhds (hwt y hy))).differentiableAt (by simp)
  have hDSd : ∀ y ∈ H ∩ ball x R, DifferentiableAt ℝ S (w' y) := fun y hy ↦
    (hS.contDiffAt (S.open_source.mem_nhds (hw'S y hy))).differentiableAt (by simp)
  have hdw' : ∀ y ∈ H ∩ ball x R, fderivWithin ℝ w' H y =
      (fderiv ℝ S.symm (w y)).comp (fderivWithin ℝ w H y) := fun y hy ↦
    fderiv_comp_fderivWithin y (hDSsd y hy) (hdw y hy) (hHu y hy.1)
  have hinv : ∀ y ∈ H ∩ ball x R, ∀ v, fderiv ℝ S (w' y) (fderiv ℝ S.symm (w y) v) = v := by
    intro y hy v
    have h := S.fderiv_apply_fderiv_symm_apply_of_mem_source (hw'S y hy) (hDSd y hy)
      (by rw [hSw' y hy]; exact hDSsd y hy) v
    rwa [hSw' y hy] at h
  -- The transported equation.
  have hcr' : ∀ y ∈ H ∩ ball x R,
      fderivWithin ℝ w' H y I - transportOneForm S (B p) (y, w' y) I =
        transportStructure S (J p) (y, w' y)
          (fderivWithin ℝ w' H y 1 - transportOneForm S (B p) (y, w' y) 1) := by
    intro y hy
    simp only [transportOneForm, transportStructure, ContinuousLinearMap.comp_apply,
      hSw' y hy, hdw' y hy]
    rw [← map_sub, ← map_sub, hinv y hy, hcr y hy]
  have hsq' : ∀ y ∈ H ∩ ball x R, ∀ v, transportStructure S (J p) (y, w' y)
      (transportStructure S (J p) (y, w' y) v) = -v := by
    intro y hy v
    rw [transportStructure_eq_pullbackEnd]
    exact S.pullbackEnd_apply_pullbackEnd_apply (hw'S y hy) (hDSd y hy)
      (by rw [hSw' y hy]; exact hDSsd y hy) (by rw [hSw' y hy]; exact hsq y hy) v
  -- Energy comparison.
  have hb1 : ∀ y ∈ H ∩ ball x R, 1 + ‖fderivWithin ℝ w' H y 1‖ ^ 2 ≤
      (1 + Λ₁ ^ 2) * (1 + ‖fderivWithin ℝ w H y 1‖ ^ 2) := by
    intro y hy
    have hn : ‖fderivWithin ℝ w' H y 1‖ ≤ Λ₁ * ‖fderivWithin ℝ w H y 1‖ := by
      rw [hdw' y hy, ContinuousLinearMap.comp_apply]
      refine ((fderiv ℝ S.symm (w y)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      have h := hΛ₁ (w' y) (hw'K y hy)
      simp only [hSw' y hy] at h
      exact h
    have h0 := norm_nonneg (fderivWithin ℝ w' H y 1)
    nlinarith [mul_self_le_mul_self h0 hn, sq_nonneg Λ₁,
      sq_nonneg ‖fderivWithin ℝ w H y 1‖]
  have hmeas : MeasurableSet (H ∩ ball x r) :=
    (isClosed_le continuous_const continuous_im).measurableSet.inter measurableSet_ball
  have hsubr : H ∩ ball x r ⊆ H ∩ ball x R := inter_subset_inter_right _ (ball_subset_ball hrR.le)
  have hI' : ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ w' H y 1‖ ^ 2) ≤
      (1 + Λ₁ ^ 2) * ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ w H y 1‖ ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (integrableOn_one_add_sq_halfDisc hrR (hw'.of_le (by norm_num)))
      ((integrableOn_one_add_sq_halfDisc hrR (hw.of_le (by norm_num))).const_mul _) hmeas
      fun y hy ↦ hb1 y (hsubr hy)
  have hE' : ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ w' H y 1‖ ^ 2) < δ₃ := by
    refine hI'.trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at hE
    linarith
  have hmain := hp (u := w') hx hz hρ hrR hzρ hw' hcr' hsq'
    (fun y hy ↦ huL y hy)
    (fun y hy ↦ (hclose y hy).2.trans_le (min_le_left _ _)) hE'
  -- Back to `w`.
  have hIpos : 0 ≤ ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ w H y 1‖ ^ 2) :=
    setIntegral_nonneg hmeas fun y _ ↦ by positivity
  rcases hρ.eq_or_lt with rfl | hρpos
  · simpa using mul_nonneg (by positivity : (0 : ℝ) ≤ (1 + Λ₂ ^ 2) * C₃ * (1 + Λ₁ ^ 2)) hIpos
  have hzH : z ∈ H ∩ ball x R := ⟨hz, ball_subset_ball hrR.le (hzρ (mem_ball_self hρpos))⟩
  have hb2 : 1 + ‖fderivWithin ℝ w H z 1‖ ^ 2 ≤
      (1 + Λ₂ ^ 2) * (1 + ‖fderivWithin ℝ w' H z 1‖ ^ 2) := by
    have hn : ‖fderivWithin ℝ w H z 1‖ ≤ Λ₂ * ‖fderivWithin ℝ w' H z 1‖ := by
      rw [hdw' z hzH, ContinuousLinearMap.comp_apply]
      conv_lhs => rw [← hinv z hzH (fderivWithin ℝ w H z 1)]
      exact ((fderiv ℝ S (w' z)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hΛ₂ _ (hw'K z hzH)) (norm_nonneg _))
    have h0 := norm_nonneg (fderivWithin ℝ w H z 1)
    nlinarith [mul_self_le_mul_self h0 hn, sq_nonneg Λ₂,
      sq_nonneg ‖fderivWithin ℝ w' H z 1‖]
  have hπρ : 0 ≤ π * ρ ^ 2 := by positivity
  calc π * ρ ^ 2 * (1 + ‖fderivWithin ℝ w H z 1‖ ^ 2)
      ≤ π * ρ ^ 2 * ((1 + Λ₂ ^ 2) * (1 + ‖fderivWithin ℝ w' H z 1‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hb2 hπρ
    _ = (1 + Λ₂ ^ 2) * (π * ρ ^ 2 * (1 + ‖fderivWithin ℝ w' H z 1‖ ^ 2)) := by ring
    _ ≤ (1 + Λ₂ ^ 2) * (C₃ * ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ w' H y 1‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ (1 + Λ₂ ^ 2) * (C₃ * ((1 + Λ₁ ^ 2) *
          ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ w H y 1‖ ^ 2))) := by gcongr
    _ = (1 + Λ₂ ^ 2) * C₃ * (1 + Λ₁ ^ 2) *
          ∫ y in H ∩ ball x r, (1 + ‖fderivWithin ℝ w H y 1‖ ^ 2) := by ring

end Main

end JainFirst.Unconditional.Extraction.SmallEnergy
