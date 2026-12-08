module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.LimitAssembly
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.WindowCover
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.DiskThreshold
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.RealJets
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.CompactGradient
import all JainFirst.StripCompactnessRescaling

/-! The fixed continuation compactness contract as used by the paper.
A source-window caller supplies the checked local upgrade on the actual
compact or moving-boundary graph; no equation, labels or jets are
assumed for the limit. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

def physicalPunctures (Z : Finset ℂ) : Finset R2 := Z.image L

def CentralContinuationLimits
    (u : ℕ → ContinuationStrip D lower upper input output) (Z : Finset ℂ) : Prop :=
  let Zr : Set R2 := (physicalPunctures Z : Set R2)
  let V := Zrᶜ
  let S := closedStrip ∩ V
  (∃ (σ : ℕ → ℕ) (v : R2 → M), StrictMono σ ∧
    TendstoLocallyUniformlyOn (fun n ↦ stripMap (u (σ n)).map) v atTop S) ∧
  ∀ (σ : ℕ → ℕ) (v : R2 → M), StrictMono σ →
    TendstoLocallyUniformlyOn (fun n ↦ stripMap (u (σ n)).map) v atTop S →
    ContMDiffOn IR I ∞ v S ∧
    (∀ z ∈ openStrip ∩ V,
      IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        ((D.complexStructure.freezeSmooth z).almostComplexStructureAt (v z))
        (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x)) v z).toLinearMap) ∧
    (∀ z ∈ S, z.2 = 0 → v z ∈ lower (stripParameter z.1)) ∧
    (∀ z ∈ S, z.2 = 1 → v z ∈ upper (stripParameter z.1)) ∧
    ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u (σ n)).map) closedStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop
      (S ∩ v ⁻¹' (extChartAt I p).source)

/-- Geometry-specific continuation charts give precisely a local compact
window upgrade of original strip values, on the same sequence and limit. -/
def NativeContinuationWindowUpgrade (i : M → Y) (K : Set M) : Prop :=
  ∀ (u : ℕ → ContinuationStrip D lower upper input output) (v : R2 → M)
    (V A : Set R2), IsOpen V → IsCompact A → V ⊆ A →
    (∀ n, MapsTo (stripMap (u n).map) closedStrip K) →
    MapsTo v (closedStrip ∩ V) K →
    ContinuousOn v (closedStrip ∩ V) →
    TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) v atTop (closedStrip ∩ V) →
    (∀ Q : Set ℂ, IsCompact Q → Q ⊆ complexStrip ∩ L ⁻¹' V →
      ∃ B, ∀ n, ∀ q ∈ L '' Q,
        ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip q‖ ≤ B) →
    ContMDiffOn IC I ∞ (v ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
    ∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ stripMap (u n).map ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (v ∘ L) ⁻¹' (extChartAt I p).source)

theorem central_continuation_limits_of_windows (hf : form.IsNondegenerate)
    {i : M → Y} (hi : Isometry i) (hiSmooth : ContMDiff I 𝓘(ℝ, Y) 1 i)
    {K : Set M} (hK : IsCompact K)
    (hClosed₀ : ∀ s, IsClosed (lower s)) (hClosed₁ : ∀ s, IsClosed (upper s))
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (u : ℕ → ContinuationStrip D lower upper input output)
    (hConf : ∀ n, MapsTo (stripMap (u n).map) closedStrip K)
    (hEstimate : ∀ n : ℕ, ∀ {z : R2} {r : ℝ}, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ q in relativeBall z r, continuationDensity D (u n).map q < δ →
      r ^ 2 * ‖fderivWithin ℝ (i ∘ stripMap (u n).map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ q in relativeBall z r, continuationDensity D (u n).map q))
    (hWindow : NativeContinuationWindowUpgrade (D := D) (lower := lower) (upper := upper)
      (input := input) (output := output) i K)
    (Z : Finset ℂ)
    (hEn : ∀ z ∈ complexStrip \ (Z : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in relativeContinuationDisk z r, continuationDensity D (u n).map q) < δ / 2) :
    CentralContinuationLimits u Z := by
  let Zr := physicalPunctures Z
  let V : Set R2 := (Zr : Set R2)ᶜ
  have hV : IsOpen V := Zr.finite_toSet.isClosed.isOpen_compl
  have hSquare := continuation_square_threshold_of_disk_threshold u Z hEn
  obtain ⟨σ,v,hσ,_,_,hconv⟩ :=
    continuation_central_compact_values hi hiSmooth hK hδ hC u hConf hEstimate Zr hSquare
  refine ⟨⟨σ,v,hσ,hconv⟩,?_⟩
  intro τ v' hτ hval
  let w (n : ℕ) := u (τ n)
  have hc : ContinuousOn v' (closedStrip ∩ V) :=
    hval.continuousOn (Eventually.of_forall fun n ↦ (w n).smooth.continuousOn.mono
      inter_subset_left).frequently
  have hcK : MapsTo v' (closedStrip ∩ V) K := fun z hz ↦
    hK.isClosed.mem_of_tendsto (hval.tendsto_at hz)
      (Eventually.of_forall fun n ↦ hConf (τ n) hz.1)
  have hLocal (V' A : Set R2) (hV' : IsOpen V') (hV'Z : V' ⊆ V)
      (hA : IsCompact A) (hV'A : V' ⊆ A) := by
    have hsub : closedStrip ∩ V' ⊆ closedStrip ∩ V := inter_subset_inter_right _ hV'Z
    apply hWindow w v' V' A hV' hA hV'A
      (fun n ↦ hConf (τ n)) (hcK.mono_left hsub) (hc.mono hsub) (hval.mono hsub)
    intro Q hQ hQS
    apply continuation_gradient_bound_on_compact hiSmooth hδ hC w (fun n ↦ hEstimate (τ n))
      (hQ.image Complex.equivRealProdCLM.continuous)
    · rintro _ ⟨z,hz,rfl⟩
      exact (hQS hz).1
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨r, hr, hR⟩ := hSquare (L z) ⟨(hQS hz).1,hV'Z (hQS hz).2⟩
      exact ⟨r,hr,hτ.tendsto_atTop.eventually hR⟩
  obtain ⟨hs,hj⟩ := continuation_bounded_windows_glue (w := fun n ↦ stripMap (w n).map) Zr hLocal
  obtain ⟨hsm,hEq,h0,h1⟩ :=
    continuation_native_limit_from_complex_upgrade hf w hV hClosed₀ hClosed₁ hval hs hj
  exact ⟨hsm,hEq,h0,h1,continuation_real_jets_of_complex w hj⟩

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.central_continuation_limits_of_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.central_continuation_limits_of_windows
