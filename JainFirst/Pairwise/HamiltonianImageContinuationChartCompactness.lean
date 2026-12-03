module

public import JainFirst.Pairwise.HamiltonianImageContinuationVariation
public import JainFirst.Floer.ContinuationEnergy
public import JainFirst.StripIntrinsicCoefficients
public import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Literal continuation strip compactness in a fixed interior chart

The native continuation equation is exactly the intrinsic perturbed
Cauchy--Riemann equation. This supplies all analytic coefficient hypotheses
for compact-window convergence in a target chart. No comparison to an
ordinary (length-independent) Hamiltonian or to a different solution set is
made. Localization into one chart is an explicit hypothesis, and neither
boundary compactness nor end breaking follows from this theorem alone.
-/

@[expose] public noncomputable section

open Bundle Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "S" => 𝓘(ℝ, ℝ × ℝ)
local notation "Q" => ChordInterval × ChordInterval

section Intrinsic

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The geometric almost complex structure at one actual source and target point. -/
def ContinuationData.targetStructure (D : ContinuationData form) (z : ℝ × ℝ) (x : M) :
    AlmostComplexStructure (TangentSpace I x) := D.complexStructure.almostComplexStructureAt (z, x)

@[simp] theorem ContinuationData.targetStructure_apply
    (D : ContinuationData form) (z : ℝ × ℝ) (x : M) (v : TangentSpace I x) :
    D.targetStructure z x v = D.complexStructure.tangentEndomorphism (z, x) v := by
  change (D.complexStructure.almostComplexStructureAt (z, x)).toLinearMap v = _
  rw [ContMDiffAlmostComplexStructureFamily.almostComplexStructureAt_toLinearMap,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply]
  rfl

/-- The actual native residual vanishes exactly when the intrinsic perturbed
differential is complex linear, for any compactified map. -/
theorem continuationNativeResidual_eq_zero_iff_intrinsic
    (D : ContinuationData form) (u : C(Q, M)) (z : ℝ × ℝ) :
    continuationNativeResidual D u z = 0 ↔
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (D.targetStructure z (stripMap u z))
        (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x)) (stripMap u) z).toLinearMap := by
  rw [form.isComplexLinearMap_perturbedMFDeriv_iff]
  simp only [SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero,
    stdComplexLineReal_eq, stdComplexLineImag_eq, ContinuationData.targetStructure_apply,
    continuationNativeResidual, continuationTimeDerivative]

/-- Every actual continuation strip solves the intrinsic Floer equation on
its whole open strip. -/
theorem ContinuationStrip.isComplexLinearMap_perturbedMFDeriv
    (u : ContinuationStrip D lower upper input output) {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (D.targetStructure z (stripMap u.map z))
      (form.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ D.hamiltonian (w, x))
        (stripMap u.map) z).toLinearMap :=
  (continuationNativeResidual_eq_zero_iff_intrinsic D u.map z).1 (u.equation z hz)

/-- The pointwise taming of the actual continuation datum, in intrinsic Floer notation. -/
theorem ContinuationData.tames_targetStructure (D : ContinuationData form)
    (hω : form.IsNondegenerate) (z : ℝ × ℝ) (x : M) : (hω.symplecticFormAt x).Tames
      (D.targetStructure z x) := by
  intro v hv
  simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, ContinuationData.targetStructure_apply]
    using D.tame z x v hv

end Intrinsic

section Model

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {form : SmoothTwoForm 𝓘(ℝ, E) M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "I" => 𝓘(ℝ, E)

/-- Agreement of two native continuation strips on any nonempty open
interior window forces equality on the whole open strip. -/
theorem ContinuationStrip.eqOn_of_eqOn_open [T2Space M] (hω : form.IsNondegenerate)
    (u v : ContinuationStrip D lower upper input output)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hne : U.Nonempty) (hUstrip : U ⊆ openStrip)
    (huv : EqOn (stripMap u.map) (stripMap v.map) U) :
    EqOn (stripMap u.map) (stripMap v.map) openStrip := by
  have hL : IsOpen openStrip := isOpen_Ioo.preimage continuous_snd
  have hC : IsPreconnected openStrip := by
    have heq : openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by ext z; simp
    rw [heq]
    exact ((convex_univ : Convex ℝ (univ : Set ℝ)).prod (convex_Ioo (0 : ℝ) 1)).isPreconnected
  exact JainFirst.UREG.eqOn_of_regular_intrinsic_floer_eq form hω
    (D.complexStructure.ofLE (by simp)) (fun _ _ ↦ 0) (fun z x ↦ D.hamiltonian (z, x))
    contMDiff_const (D.hamiltonian.contMDiff.of_le (by simp)) hL hC
    ((u.smooth.of_le (by simp)).mono fun _ hz ↦ Ioo_subset_Icc_self hz)
    ((v.smooth.of_le (by simp)).mono fun _ hz ↦ Ioo_subset_Icc_self hz)
    (fun z hz ↦ u.isComplexLinearMap_perturbedMFDeriv hz)
    (fun z hz ↦ v.isComplexLinearMap_perturbedMFDeriv hz) hU hne hUstrip huv

/-- On a compact source window and within an actual compact piece of a
canonical target chart, a native continuation sequence with bounded energy
converges off finitely many concentration points, with locally bounded
coordinate derivatives. The energy readout is the original continuation
density; the estimate does not introduce an artificial energy norm. -/
theorem exists_continuationChart_subseq_off_finset
    (hω : form.IsNondegenerate) (a : M) {C : Set E} (hC : IsCompact C)
    (hCa : C ⊆ (extChartAt I a).target) {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ δ > 0, ∀ {Ω : Set (ℝ × ℝ)}, IsOpen Ω → Ω ⊆ K → Ω ⊆ openStrip →
      ∀ (u : ℕ → ContinuationStrip D lower upper input output) {A : ℝ},
      (∀ j, MapsTo (stripMap (u j).map) Ω ((extChartAt I a).source ∩ extChartAt I a ⁻¹' C)) →
      (∀ j, (u j).energy ≤ A) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → E), StrictMono φ ∧
        ↑Z ⊆ Ω ∧ Z.card * δ ≤ A ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ y in Metric.ball z ε ∩ Ω, continuationDensity D (u (φ n)).map y) ∧
        (∀ P, IsCompact P → P ⊆ Ω \ ↑Z →
          ∃ B, ∀ n, ∀ y ∈ P, ‖fderiv ℝ (extChartAt I a ∘ stripMap (u (φ n)).map) y‖ ≤ B) ∧
        ContinuousOn v (Ω \ ↑Z) ∧ MapsTo v (Ω \ ↑Z) C ∧
        TendstoLocallyUniformlyOn (fun n ↦ extChartAt I a ∘ stripMap (u (φ n)).map) v atTop (Ω \ ↑Z) ∧
        ∀ z ∈ Ω \ ↑Z, Tendsto (fun n ↦ stripMap (u (φ n)).map z) atTop
          (𝓝 ((extChartAt I a).symm (v z))) := by
  let W : Set ((ℝ × ℝ) × E) := univ ×ˢ (chartAt E a).target
  have hW : IsOpen W := isOpen_univ.prod (chartAt E a).open_target
  have hDW : K ×ˢ C ⊆ W := by
    intro x hx
    exact ⟨mem_univ _, by simpa using hCa hx.2⟩
  have hJ : ContDiffOn ℝ 2 (TauCeti.Floer.almostComplexInChartAt I a D.targetStructure) W :=
    (JainFirst.UREG.contDiffOn_almostComplexInChartAt D.complexStructure a).of_le (by simp)
  have hX0 : ContDiffOn ℝ 2 (form.hamiltonianVectorFieldInChartAt a (fun _ _ ↦ 0)) W :=
    JainFirst.UREG.contDiffOn_hamiltonianVectorFieldInChartAt form hω (by simp)
      contMDiff_const a
  have hX : ContDiffOn ℝ 2
      (form.hamiltonianVectorFieldInChartAt a (fun z x ↦ D.hamiltonian (z, x))) W :=
    JainFirst.UREG.contDiffOn_hamiltonianVectorFieldInChartAt form hω (by simp)
      (D.hamiltonian.contMDiff.of_le (by simp)) a
  obtain ⟨δ, hδ, hCompact⟩ :=
    hω.exists_pos_forall_tendstoLocallyUniformlyOn_extChartAt_subseq_off_finset a
      hW hJ hX0 hX hK hC hCa hDW (fun z _ y _ ↦ D.tames_targetStructure hω z _)
  refine ⟨δ, hδ, ?_⟩
  intro Ω hΩ hΩK hΩstrip u A hu hA
  have hEnergy (n : ℕ) :
      ∫ z in Ω, continuationDensity D (u n).map z ≤ A :=
    (setIntegral_mono_set (u n).finiteEnergy
      (ae_restrict_of_forall_mem ((isOpen_Ioo.preimage continuous_snd).measurableSet)
        (fun _ hz ↦ (u n).density_nonneg hz)) (Eventually.of_forall hΩstrip)).trans (hA n)
  have heq (n : ℕ) : continuationDensity D (u n).map = form.floerEnergyDensity
      (fun _ _ ↦ 0) (fun z x ↦ D.hamiltonian (z, x)) (stripMap (u n).map) :=
    funext (u n).density_eq_intrinsic
  obtain ⟨φ, Z, v, hφ, hZ, hcard, hconc, hbd, hv, hvC, hconv, hl⟩ :=
    hCompact (u := fun n ↦ stripMap (u n).map) hΩ hΩK
      (fun n ↦ ((u n).smooth.of_le (by simp)).mono fun _ hz ↦ Ioo_subset_Icc_self (hΩstrip hz))
      (fun n _ hz ↦ (u n).isComplexLinearMap_perturbedMFDeriv (hΩstrip hz)) hu
      (fun n ↦ by rw [← heq n]; exact (u n).finiteEnergy.mono_set hΩstrip)
      (fun n ↦ by rw [← heq n]; exact hEnergy n)
  refine ⟨φ, Z, v, hφ, hZ, hcard, ?_, hbd, hv, hvC, hconv, hl⟩
  intro z hz r hr
  filter_upwards [hconc z hz r hr] with n hn
  rw [heq]
  exact hn

end Model

end JainFirst.Floer
