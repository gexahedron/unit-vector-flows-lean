module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmActualEndFrame
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedGlobal
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmNormalizedEndAttachment
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCoreModel
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmPointwisePrincipal
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmLiteralOperator
import all JainFirst.Native.StripAnalysis.FibreDefect

/-! Compose the original weighted coefficient attachment, matching
signed ends, and compact interior into Fredholmness of the literal
completed state derivative, without reselecting a chart or weight. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer Analysis NativeInterface.V2 Unconditional.ContinuationData
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set M}

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Endo" => E →L[ℝ] E
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- A signed frame only reads the actual principal on the closed physical width.
Changing its irrelevant off-strip values changes none of its analytic data. -/
def SignedContinuationTimeEndFrame.retargetPrincipalOnClosed
    {positive : Bool} {a r : ℝ} {J J' : Point → Endo}
    (F : SignedContinuationTimeEndFrame positive a r planes J)
    (hJ : ∀ z ∈ Floer.closedStrip, J z = J' z) :
    SignedContinuationTimeEndFrame positive a r planes J' where
  __ := F
  intertwines z hz v := by rw [← hJ z hz.2]; exact F.intertwines z hz v

namespace ContinuationSectionCoefficients

variable {S : SpatialStripTube I (M := M) δ planes}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {a₀ : HilbertParameters}
  {Ψ : StripW1p δ planes 4 × HilbertParameters → StripLp (E := E) 4}
  {L : StripW1p δ planes 4 →L[ℝ] StripLp (E := E) 4}

theorem completedDerivative_isFredholm_of_actualNormalizedEnds
    (C : ContinuationSectionCoefficients (Z := Z) S family a₀ Ψ L)
    (hω : form.IsNondegenerate) (hδ : 0 ≤ δ) {r : ℝ} (hr : 0 < r)
    (hJ : ∀ z ∈ Floer.closedStrip, C.statePrincipal z =
      S.continuationPrincipalInFrame (family.data a₀) z 0)
    (hLag : ∀ b s, (continuationActualForm S hω (s, if b = true then (1 : ℝ) else 0)).IsLagrangian
      (planes b s))
    (β : Bool → ℝ → Z) (hβ : ∀ p, ContDiffOn ℝ ∞ (β p) Width)
    (hTail : ∀ p, ∃ B ≥ 0, ∀ᶠ s in tail p, ∀ t ∈ Width, ‖C.background (s,t) - β p t‖ ≤ B * Real.exp (-r * |s|))
    (Proj : Bool → ℝ → Endo) (ProjEnd : Bool → Bool → Endo)
    (hProj : ∀ b, ContDiff ℝ ∞ (Proj b)) (hP : ∀ b s, (Proj b s).range = planes b s)
    (hPi : ∀ b s v, Proj b s (Proj b s v) = Proj b s v)
    (hQi : ∀ p b v, ProjEnd p b (ProjEnd p b v) = ProjEnd p b v)
    (hRate : ∀ p b, ∃ A > (0 : ℝ), ∀ᶠ s in tail p,
      ‖Proj b s - ProjEnd p b‖ + ‖deriv (Proj b) s‖ ≤ A * Real.exp (-r * |s|))
    (hEnd : ∀ p,
      NormalizedEndAttachment δ (ProjEnd p false).range (ProjEnd p true).range
        (fun t ↦ C.principal (a₀, β p t, 0))
        (fun t ↦ fderiv ℝ (fun x : E ↦ C.zeroth (a₀, β p t, x)) 0)) : L.IsFredholm := by
  classical
  let J := continuationActualPrincipal S (family.data a₀)
  let σ := continuationActualForm S hω
  let Jp := stripAlmostComplexPrincipal J
  have hJp (z : Point) (hz : z ∈ Floer.closedStrip) : C.statePrincipal z = Jp z := hJ z hz
  have hJs : ContDiffOn ℝ ∞ Jp Floer.closedStrip := C.statePrincipal_smooth.congr (fun z hz ↦ (hJp z hz).symm)
  have hComp (z : Point) : (σ z).Compatible (J z) := continuationActualPrincipal_compatible S (family.data a₀) hω z
  have hF (p : Bool) :
      ∃ F : SignedContinuationTimeEndFrame p (if p then δ else -δ) r planes C.statePrincipal,
        ∃ B ≥ (0 : ℝ), ∀ z ∈ ({z | F.depth < signedStripTailLength (!p) z} ∩ openStrip),
          ‖stripFibreCRCorrection F.intoModel F.principal C.statePotential F.potential z‖ ≤ B * Real.exp (-r * |z.1|) ∧
          ‖stripFibreCRCorrection F.outOfModel C.statePrincipal F.potential C.statePotential z‖ ≤ B * Real.exp (-r * |z.1|) := by
    obtain ⟨B,hB,hT⟩ := hTail p
    let Q (b : Bool) (_ : ℝ) := (ProjEnd p b).range
    have hQ (b : Bool) (s : ℝ) : (ProjEnd p b).range = Q b s := rfl
    have hJt : ContDiffOn ℝ ∞ (fun t ↦ C.principal (a₀, β p t,0)) Width :=
      (C.exactTimeReference p (β p) (hβ p)
        (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr p) hB hT).1
    exact C.exists_actualSignedEndFrame_with_covariantDefect p hr (β p) (hβ p) hB hT Q
      Proj (ProjEnd p) hProj hP hQ hPi (hQi p) (hRate p) (fun M hM ↦ by
        have hQ' : (fun b (_ : ℝ) ↦ if b = true then (ProjEnd p true).range else (ProjEnd p false).range) = Q := by
          funext b s
          cases b <;> rfl
        rw [← hQ']
        exact (hEnd p).signedInvertible hδ p hJt M hM)
  choose F hCov using hF
  obtain ⟨c,hCore⟩ := exists_continuation_coreModel_of_one_actual_plane (σ (0,0)) (J (0,0))
    (planes false 0) (hComp (0,0)) (hLag false 0)
  obtain ⟨M,hM,hLit⟩ := C.exists_exactStateOperator
  obtain ⟨Jmax,Zmax,hJm,hZm,hBounds⟩ := C.exists_stateCoefficient_bound
  have hOpen : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hJR : ∀ᵐ z ∂(volume.restrict Floer.openStrip : Measure Point), C.statePrincipal z = Jp z := by
    filter_upwards [ae_restrict_mem hOpen.measurableSet] with z hz
    exact hJp z (Ioo_subset_Icc_self hz)
  have hSymbol : ∀ᵐ z ∂(volume.restrict openStrip : Measure Point), ∀ q : E × E × E,
      M z q = q.2.1 + Jp z q.2.2 + C.statePotential z q.1 := by
    filter_upwards [hM,hJR] with z h hz q
    rw [← hz]
    exact h q
  let F' (p : Bool) := (F p).retargetPrincipalOnClosed hJp
  have hCov' (p : Bool) : ∃ B ≥ (0 : ℝ), ∀ z ∈
      ({z | (F' p).depth < signedStripTailLength (!p) z} ∩ openStrip),
      ‖stripFibreCRCorrection (F' p).intoModel (F' p).principal C.statePotential (F' p).potential z‖ ≤
        B * Real.exp (-r * |z.1|) ∧
      ‖stripFibreCRCorrection (F' p).outOfModel Jp (F' p).potential C.statePotential z‖ ≤
        B * Real.exp (-r * |z.1|) := by
    obtain ⟨B,hB,h⟩ := hCov p
    refine ⟨B,hB,fun z hz ↦ ?_⟩
    have he := h z hz
    change ‖stripFibreCRCorrection (F p).intoModel (F p).principal C.statePotential (F p).potential z‖ ≤
        B * Real.exp (-r * |z.1|) ∧
      ‖stripFibreCRCorrection (F p).outOfModel Jp (F p).potential C.statePotential z‖ ≤ B * Real.exp (-r * |z.1|)
    have H := hJp z (Ioo_subset_Icc_self hz.2)
    exact ⟨he.1, by
      simpa only [stripFibreCRCorrection, H] using he.2⟩
  have hPrincipalBound (z : Point) (hz : z ∈ openStrip) : ‖Jp z‖ ≤ Jmax := by
    rw [← hJp z (Ioo_subset_Icc_self hz)]
    exact (hBounds z).1
  rw [← hLit]
  exact continuation_isFredholm_of_exactSignedFrames δ hδ c σ planes J C.statePotential hJs
    (fun z _ ↦ hComp z) hLag Proj hProj hP M hSymbol
    ⟨Jmax,hJm,hPrincipalBound⟩
    C.statePotential_smooth.continuousOn ⟨Zmax,hZm,fun z _ ↦ (hBounds z).2⟩
    hr F' hCov' hCore

end ContinuationSectionCoefficients
/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.completedDerivative_isFredholm_of_actualNormalizedEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ContinuationSectionCoefficients.completedDerivative_isFredholm_of_actualNormalizedEnds

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
