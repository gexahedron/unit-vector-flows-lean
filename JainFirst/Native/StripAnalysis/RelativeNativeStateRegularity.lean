module

public import JainFirst.Native.StripAnalysis.RelativeSardSmalePullback
public import JainFirst.NativeInterface.V2.StripSectionChartRelative
import all JainFirst.Floer.Strip

/-! The local residual regularity condition on the actual native full-state witness. -/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Native.StripAnalysis

open JainFirst.Floer JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000

variable {E H M Λ Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [TopologicalSpace Z] {σ : SmoothTwoForm I M}
  {L₀ L₁ : Set M} {δ : ℝ}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The regular state operator is literally the derivative of a realized
full-state section at a smooth coordinate of the actual native strip. -/
def ActualStripStateRegular (lower upper : BraneData I M) (δ : ℝ)
    {A : StripData (I := I) (M := M) σ} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) : Prop :=
  ∃ c : StripSectionChart A input output 4 δ,
    c.SectionRealized A input output lower upper ∧
    ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
      Surjective (fderiv ℝ c.sectionMap b)

variable (pair : Λ → StripData (I := I) (M := M) σ) (param : Z → Λ)
  (input output : ∀ z : Z, HamiltonianChord (pair (param z)) L₀ L₁)
  (u : ∀ z, Strip (pair (param z)) (input z) (output z))
  (z₀ : Z) (lower upper : BraneData I M)
  (chart : StripSectionChart (pair (param z₀)) (input z₀) (output z₀) 4 δ)

local notation "W" => StripW1p δ chart.planes 4
local notation "Y" => StripLp (E := E) 4
local notation "μ" => volume.restrict openStrip

/-- In a certified joint chart, continuous recovery of the actual smooth
nearby strips pulls the local Sard–Smale conclusion back to their carrier.
The test for regularity uses the very same map, frame and raw state. -/
theorem exists_actualStripStateRegular_badNeighborhood
    (hChart : chart.SectionRealized (pair (param z₀)) (input z₀) (output z₀) lower upper)
    (U : Set W) (hU : IsOpen U) (hsub : U ⊆ chart.region)
    (C : W × Λ → Y) (hC : ContDiffOn ℝ ∞ C (U ×ˢ univ))
    (hResidual : ∀ b ∈ chart.core ∩ U, ∀ a,
      (C (b, a) : ℝ × ℝ → E) =ᵐ[μ] fun w ↦
        Real.exp (δ * |w.1|) • chart.frame b w
          (stripResidual (pair a) (chart.map b) w))
    (read : Z → W) (hRead : ContinuousAt read z₀) (hParam : ContinuousAt param z₀)
    (hNear : ∀ᶠ z in 𝓝 z₀, read z ∈ chart.core ∩ U ∧ chart.map (read z) = (u z).map)
    (hFred : ((fderiv ℝ C (read z₀, param z₀)).comp (ContinuousLinearMap.inl ℝ W Λ)).IsFredholm)
    (hOnto : Surjective (fderiv ℝ C (read z₀, param z₀))) :
    ∃ N ∈ 𝓝 z₀, ∃ B : Set Λ, IsNowhereDense B ∧
      ∀ z ∈ N, ¬ ActualStripStateRegular lower upper δ (u z) → param z ∈ B := by
  have hZero : ∀ᶠ z in 𝓝 z₀, C (read z, param z) = 0 := by
    filter_upwards [hNear] with z hz
    apply Lp.ext
    filter_upwards [hResidual _ hz.1 (param z), Lp.coeFn_zero E 4 μ,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with w hw h₀ hwS
    rw [hw, h₀]
    have hEquation : stripResidual (pair (param z)) (chart.map (read z)) w = 0 := by
      rw [hz.2]
      exact (u z).equation w hwS
    rw [hEquation, map_zero, smul_zero, Pi.zero_apply]
  have hCont : ContDiffAt ℝ ∞ C (read z₀, param z₀) :=
    hC.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hNear.self_of_nhds.1.2, mem_univ _⟩)
  let _ : CompleteSpace W := Submodule.topologicalClosure.completeSpace _
  apply exists_nativeRelative_badParameterNeighborhood param read C 0
    (fun z ↦ ActualStripStateRegular lower upper δ (u z)) z₀ hParam hRead hZero.self_of_nhds
    hCont hFred hOnto hZero
  filter_upwards [hNear, hZero] with z hNearZ hZeroZ
  intro hSurj
  let c := chart.withRelativeSection (input z) (output z) U (fun b ↦ C (b, param z))
  have hCz : ContDiffOn ℝ ∞ (fun b ↦ C (b, param z)) U :=
    hC.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hb ↦ ⟨hb, mem_univ _⟩)
  have hReal := chart.withRelativeSection_realized (input z) (output z)
    lower upper hChart U hU hsub _ hCz (fun b hb ↦ hResidual b hb (param z))
  exact ⟨c, hReal, read z, hNearZ.1, hNearZ.2, hZeroZ, hSurj⟩

end JainFirst.Native.StripAnalysis
