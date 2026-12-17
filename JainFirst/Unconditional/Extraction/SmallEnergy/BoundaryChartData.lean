module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryTransport
public import JainFirst.Unconditional.Extraction.SmallEnergy.ChartFree
import TauCeti.Analysis.Complex.Basic

/-!
# Small energy, boundary: chart representatives of data on a half-plane

The boundary estimate (McDuff–Salamon, *J-holomorphic curves*, 2nd ed., Lemma 4.3.1 (ii), §8.1,
Remark 4.3.2) concerns data `J(z)`, `K_s(z)`, `K_t(z)` that matter only for `z` in the closed
upper half-plane `H = {z | 0 ≤ z.2}` of `ℝ × ℝ`. The proofs read the data in charts and use them
on an open neighbourhood of the edge. The hypothesis format `HalfChartDataConverge` therefore asks,
in every chart of the target, for *representatives*: maps that are `C²` (structures) and `C³`
(Hamiltonian vector fields) on `U × target` for an open `U ⊆ ℝ × ℝ`, converge there, and agree
with the chart expressions of the data on `(U ∩ H) × target`. For data that are smooth across the
edge the representatives are the chart expressions themselves
(`halfChartDataConverge_of_chartData`); for data smooth only up to the edge they are the reflection
extensions of the chart expressions. The loss of one derivative on the vector fields is the
derivative loss of the boundary argument (Remark 4.3.2: the Frauenfelder metric of the graph
structure involves first derivatives of the one-form).

The file also converts the representatives to the complex source coordinate used by the
half-disc estimate (`complexChartStructure`, `complexChartOneForm`).
-/

@[expose] public noncomputable section

open Complex ContinuousLinearMap Filter Function MeasureTheory Metric Real Set Topology TauCeti
open scoped Manifold OnePoint

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

/-- The closed upper half-plane of `ℝ × ℝ`. -/
def upperHalf : Set (ℝ × ℝ) := {z | 0 ≤ z.2}

section Defs

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

/-- **Chart representatives on a half-plane window.** In every chart at `α`, the structures and
the Hamiltonian vector fields of the data agree on `(U ∩ H) × target` with maps that are `C²` and
`C³` on `U × target` and converge there in `C²` and `C³` as `p → ∞`. -/
def HalfChartDataConverge (ω : SmoothTwoForm I M)
    (J : OnePoint ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x))
    (Ks Kt : OnePoint ℕ → ℝ × ℝ → M → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ α : M, ∃ (Ĵ : OnePoint ℕ → (ℝ × ℝ) × E → E →L[ℝ] E) (Xs Xt : OnePoint ℕ → (ℝ × ℝ) × E → E),
    (∀ p, ContDiffOn ℝ 2 (Ĵ p) (U ×ˢ (extChartAt I α).target)) ∧
    (∀ p, ContDiffOn ℝ 3 (Xs p) (U ×ˢ (extChartAt I α).target)) ∧
    (∀ p, ContDiffOn ℝ 3 (Xt p) (U ×ˢ (extChartAt I α).target)) ∧
    (∀ q ∈ U ×ˢ (extChartAt I α).target,
      TendstoContDiffAt ℝ 2 (fun m : ℕ ↦ Ĵ m) (Ĵ ∞) atTop q) ∧
    (∀ q ∈ U ×ˢ (extChartAt I α).target,
      TendstoContDiffAt ℝ 3 (fun m : ℕ ↦ Xs m) (Xs ∞) atTop q) ∧
    (∀ q ∈ U ×ˢ (extChartAt I α).target,
      TendstoContDiffAt ℝ 3 (fun m : ℕ ↦ Xt m) (Xt ∞) atTop q) ∧
    (∀ p, ∀ q ∈ (U ∩ upperHalf) ×ˢ (extChartAt I α).target,
      Ĵ p q = Floer.almostComplexInChartAt I α (J p) q ∧
      Xs p q = ω.hamiltonianVectorFieldInChartAt α (Ks p) q ∧
      Xt p q = ω.hamiltonianVectorFieldInChartAt α (Kt p) q)

end Defs

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear change from the complex source coordinate to `ℝ × ℝ`. -/
def complexToReal : ℂ × E →L[ℝ] (ℝ × ℝ) × E :=
  ((equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp (ContinuousLinearMap.fst ℝ ℂ E)).prod
    (ContinuousLinearMap.snd ℝ ℂ E)

@[simp] theorem complexToReal_apply (q : ℂ × E) :
    complexToReal q = (equivRealProdCLM q.1, q.2) := rfl

theorem contDiff_complexToReal {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun q : ℂ × E ↦ (equivRealProdCLM q.1, q.2)) :=
  (complexToReal (E := E)).contDiff

/-- A structure read in the complex source coordinate. -/
def complexChartStructure (Ĵ : (ℝ × ℝ) × E → E →L[ℝ] E) (q : ℂ × E) : E →L[ℝ] E :=
  Ĵ (equivRealProdCLM q.1, q.2)

/-- The coefficients `(a, b)` of a one-form `a ds + b dt`, as a one-form on `ℂ`. -/
def oneFormOfPair (a : E × E) : ℂ →L[ℝ] E :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a.1 + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight a.2).comp
    (equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)

theorem contDiff_oneFormOfPair : ContDiff ℝ ⊤ (oneFormOfPair (E := E)) := by
  unfold oneFormOfPair
  exact ((contDiff_const.smulRight contDiff_fst).add
    (contDiff_const.smulRight contDiff_snd)).clm_comp contDiff_const

@[simp] theorem oneFormOfPair_one (a : E × E) : oneFormOfPair a 1 = a.1 := by
  simp [oneFormOfPair]

@[simp] theorem oneFormOfPair_I (a : E × E) : oneFormOfPair a I = a.2 := by
  simp [oneFormOfPair]

/-- The one-form `Xs ds + Xt dt` read in the complex source coordinate. -/
def complexChartOneForm (Xs Xt : (ℝ × ℝ) × E → E) (q : ℂ × E) : ℂ →L[ℝ] E :=
  oneFormOfPair (Xs (equivRealProdCLM q.1, q.2), Xt (equivRealProdCLM q.1, q.2))

@[simp] theorem complexChartOneForm_one (Xs Xt : (ℝ × ℝ) × E → E) (q : ℂ × E) :
    complexChartOneForm Xs Xt q 1 = Xs (equivRealProdCLM q.1, q.2) := by
  simp [complexChartOneForm]

@[simp] theorem complexChartOneForm_I (Xs Xt : (ℝ × ℝ) × E → E) (q : ℂ × E) :
    complexChartOneForm Xs Xt q I = Xt (equivRealProdCLM q.1, q.2) := by
  simp [complexChartOneForm]

theorem contDiffOn_complexChartStructure {n : ℕ} {Ĵ : (ℝ × ℝ) × E → E →L[ℝ] E}
    {W : Set ((ℝ × ℝ) × E)} (hĴ : ContDiffOn ℝ n Ĵ W) :
    ContDiffOn ℝ n (complexChartStructure Ĵ) (complexToReal ⁻¹' W) :=
  hĴ.comp contDiff_complexToReal.contDiffOn fun _ hq ↦ hq

theorem contDiffOn_complexChartOneForm {n : ℕ} {Xs Xt : (ℝ × ℝ) × E → E}
    {W : Set ((ℝ × ℝ) × E)} (hXs : ContDiffOn ℝ n Xs W) (hXt : ContDiffOn ℝ n Xt W) :
    ContDiffOn ℝ n (complexChartOneForm Xs Xt) (complexToReal ⁻¹' W) := by
  have hc : ContDiffOn ℝ n (fun q : ℂ × E ↦ (equivRealProdCLM q.1, q.2))
      (complexToReal ⁻¹' W) := contDiff_complexToReal.contDiffOn
  exact ((contDiff_oneFormOfPair (E := E)).of_le le_top).comp_contDiffOn
    ((hXs.comp hc fun _ hq ↦ hq).prodMk (hXt.comp hc fun _ hq ↦ hq))

/-- Composition with the fixed linear map `complexToReal` preserves convergence. -/
theorem tendstoContDiffAt_comp_complexToReal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {n : ℕ} {f : OnePoint ℕ → (ℝ × ℝ) × E → F} {W : Set ((ℝ × ℝ) × E)}
    (hW : IsOpen W) (hf : ∀ p, ContDiffOn ℝ n (f p) W) {q : ℂ × E} (hq : complexToReal q ∈ W)
    (hc : TendstoContDiffAt ℝ n (fun m : ℕ ↦ f m) (f ∞) atTop (complexToReal q)) :
    TendstoContDiffAt ℝ n (fun m : ℕ ↦ fun y : ℂ × E ↦ f m (equivRealProdCLM y.1, y.2))
      (fun y ↦ f ∞ (equivRealProdCLM y.1, y.2)) atTop q := by
  have hL : ContDiff ℝ n (fun q : ℂ × E ↦ (equivRealProdCLM q.1, q.2)) :=
    contDiff_complexToReal
  have hW' : IsOpen (complexToReal ⁻¹' W : Set (ℂ × E)) :=
    hW.preimage complexToReal.continuous
  have hev : ∀ᶠ y : ℕ × (ℂ × E) in atTop ×ˢ 𝓝 q, complexToReal y.2 ∈ W :=
    tendsto_snd (hW'.mem_nhds hq)
  exact TendstoContDiffAt.comp (f := fun _ : ℕ ↦ fun q : ℂ × E ↦ (equivRealProdCLM q.1, q.2))
    hc
    hL.contDiffAt.tendstoContDiffAt_const
    (hev.mono fun y hy ↦ (hf y.1).contDiffAt (hW.mem_nhds hy))
    (Eventually.of_forall fun _ ↦ hL.contDiffAt) ((hf ∞).contDiffAt (hW.mem_nhds hq))
    hL.contDiffAt

theorem tendstoContDiffAt_complexChartStructure {n : ℕ}
    {Ĵ : OnePoint ℕ → (ℝ × ℝ) × E → E →L[ℝ] E} {W : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hĴ : ∀ p, ContDiffOn ℝ n (Ĵ p) W) {q : ℂ × E} (hq : complexToReal q ∈ W)
    (hc : TendstoContDiffAt ℝ n (fun m : ℕ ↦ Ĵ m) (Ĵ ∞) atTop (complexToReal q)) :
    TendstoContDiffAt ℝ n (fun m : ℕ ↦ complexChartStructure (Ĵ m))
      (complexChartStructure (Ĵ ∞)) atTop q :=
  tendstoContDiffAt_comp_complexToReal hW hĴ hq hc

theorem tendstoContDiffAt_complexChartOneForm {n : ℕ}
    {Xs Xt : OnePoint ℕ → (ℝ × ℝ) × E → E} {W : Set ((ℝ × ℝ) × E)} (hW : IsOpen W)
    (hXs : ∀ p, ContDiffOn ℝ n (Xs p) W) (hXt : ∀ p, ContDiffOn ℝ n (Xt p) W) {q : ℂ × E}
    (hq : complexToReal q ∈ W)
    (hcs : TendstoContDiffAt ℝ n (fun m : ℕ ↦ Xs m) (Xs ∞) atTop (complexToReal q))
    (hct : TendstoContDiffAt ℝ n (fun m : ℕ ↦ Xt m) (Xt ∞) atTop (complexToReal q)) :
    TendstoContDiffAt ℝ n (fun m : ℕ ↦ complexChartOneForm (Xs m) (Xt m))
      (complexChartOneForm (Xs ∞) (Xt ∞)) atTop q := by
  have hW' : IsOpen (complexToReal ⁻¹' W : Set (ℂ × E)) :=
    hW.preimage complexToReal.continuous
  have hev : ∀ᶠ y : ℕ × (ℂ × E) in atTop ×ˢ 𝓝 q, complexToReal y.2 ∈ W :=
    tendsto_snd (hW'.mem_nhds hq)
  have hs := tendstoContDiffAt_comp_complexToReal hW hXs hq hcs
  have ht := tendstoContDiffAt_comp_complexToReal hW hXt hq hct
  have hcd (X : OnePoint ℕ → (ℝ × ℝ) × E → E) (hX : ∀ p, ContDiffOn ℝ n (X p) W) (p : OnePoint ℕ)
      (y : ℂ × E) (hy : complexToReal y ∈ W) :
      ContDiffAt ℝ n (fun y : ℂ × E ↦ X p (equivRealProdCLM y.1, y.2)) y :=
    ((hX p).contDiffAt (hW.mem_nhds hy)).comp y contDiff_complexToReal.contDiffAt
  have hpair := hs.prodMk ht (hev.mono fun y hy ↦ hcd Xs hXs _ _ hy)
    (hev.mono fun y hy ↦ hcd Xt hXt _ _ hy) (hcd Xs hXs ∞ q hq) (hcd Xt hXt ∞ q hq)
  have hΨ : ContDiff ℝ n (oneFormOfPair (E := E)) := (contDiff_oneFormOfPair).of_le le_top
  exact TendstoContDiffAt.comp (g := fun _ : ℕ ↦ oneFormOfPair) hΨ.contDiffAt.tendstoContDiffAt_const
    hpair (Eventually.of_forall fun _ ↦ hΨ.contDiffAt)
    (hev.mono fun y hy ↦ (hcd Xs hXs _ _ hy).prodMk (hcd Xt hXt _ _ hy)) hΨ.contDiffAt
    ((hcd Xs hXs ∞ q hq).prodMk (hcd Xt hXt ∞ q hq))

end Complex

end JainFirst.Unconditional.Extraction.SmallEnergy
