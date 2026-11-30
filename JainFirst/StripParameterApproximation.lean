module

public import JainFirst.StripCompatibleParameters
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Exact Lᵖ lifts of compatible parameter test terms

Supported `Cᵏ` compatible fields are actual Banach directions, so their terms
`Y(u) w` lift exactly. A fixed spatial cutoff which is one along the strip lets
the same parameter space realize all time-supported compact tests. In particular,
no assertion that a fixed `C_ε` space contains every smooth compact test is needed.
The only realization input left for the nonlinear strip section is identification
of its parameter derivative with the constructed bounded linear action.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {S X V : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
  {μ : Measure S} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {K : Compacts X}
  {u : S → X} (hu : Continuous u) {w : S → V} (hw : MemLp w p μ)

omit [FiniteDimensional ℝ V] in
private theorem norm_supported_apply_le
    (Y : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K) (x : X) : ‖Y x‖ ≤ ‖Y‖ := by
  simpa only [norm_iteratedFDeriv_zero] using
    Y.norm_iteratedFDeriv_le_norm (Nat.zero_le k) x

omit [Fact (1 ≤ p)] in
include hu hw in
private theorem memLp_supportedAction
    (Y : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K) :
    MemLp (fun z ↦ Y (u z) (w z)) p μ := by
  have hY : MemLp (fun z ↦ Y (u z)) ∞ μ :=
    memLp_top_of_bound (Y.contDiff.continuous.comp hu).aestronglyMeasurable ‖Y‖
      (Eventually.of_forall fun z ↦ norm_supported_apply_le Y (u z))
  exact (ContinuousLinearMap.id ℝ (V →L[ℝ] V)).memLp_of_bilin p hY hw

/-- The bounded linear parameter term `Y ↦ Y(u) w` on the supported `Cᵏ` Banach space. -/
def supportedAction : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K →L[ℝ] Lp V p μ :=
  let L : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K →ₗ[ℝ] Lp V p μ :=
    { toFun Y := (memLp_supportedAction hu hw Y).toLp _
      map_add' Y Z := by
        apply Lp.ext
        filter_upwards [(memLp_supportedAction hu hw (Y + Z)).coeFn_toLp,
          (memLp_supportedAction hu hw Y).coeFn_toLp,
          (memLp_supportedAction hu hw Z).coeFn_toLp,
          Lp.coeFn_add ((memLp_supportedAction hu hw Y).toLp _)
            ((memLp_supportedAction hu hw Z).toLp _)] with z hsum hY hZ ha
        rw [hsum, ha]
        simp only [Pi.add_apply, hY, hZ, NormedContDiffMapSupportedIn.coe_add, add_apply]
      map_smul' c Y := by
        apply Lp.ext
        filter_upwards [(memLp_supportedAction hu hw (c • Y)).coeFn_toLp,
          (memLp_supportedAction hu hw Y).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_supportedAction hu hw Y).toLp _)] with z hc hY hs
        simp only [RingHom.id_apply]
        rw [hc, hs]
        simp only [Pi.smul_apply, hY, NormedContDiffMapSupportedIn.coe_smul, smul_apply] }
  L.mkContinuous ‖hw.toLp w‖ fun Y ↦ by
    rw [mul_comm]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(memLp_supportedAction hu hw Y).coeFn_toLp, hw.coeFn_toLp] with z hY hwz
    change ‖(memLp_supportedAction hu hw Y).toLp _ z‖ ≤ ‖Y‖ * ‖hw.toLp w z‖
    rw [hY, hwz]
    exact ((Y (u z)).le_opNorm (w z)).trans
      (mul_le_mul_of_nonneg_right (norm_supported_apply_le Y (u z)) (norm_nonneg _))

/-- The parameter action has the stated pointwise value almost everywhere. -/
theorem coeFn_supportedAction
    (Y : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K) :
    supportedAction hu hw Y =ᵐ[μ] fun z ↦ Y (u z) (w z) :=
  (memLp_supportedAction hu hw Y).coeFn_toLp

/-- The actual parameter derivative candidate on the closed compatible Banach subspace. -/
def compatibleParameterAction (σ : SymplecticForm V) (J : X → AlmostComplexStructure V) :
    compatibleDirections (k := k) (K := K) σ J →L[ℝ] Lp V p μ :=
  (supportedAction hu hw).comp (compatibleDirections σ J).subtypeL

/-- Every supported compatible test term is an exact parameter image, hence belongs to
its closed range. The conclusion is the approximation premise used by universal regularity. -/
theorem exact_lift_supportedCompatible
    (σ : SymplecticForm V) (J : X → AlmostComplexStructure V)
    {Y : X → V →L[ℝ] V} (hY : ContDiff ℝ k Y) (hYK : tsupport Y ⊆ K)
    (hYJ : ∀ x, (Y x : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J x)) :
    ∃ y : Lp V p μ, y =ᵐ[μ] (fun z ↦ Y (u z) (w z)) ∧
      y ∈ closure (range (compatibleParameterAction (k := k) (K := K) hu hw σ J)) := by
  let Yb : NormedContDiffMapSupportedIn X (V →L[ℝ] V) k K :=
    NormedContDiffMapSupportedIn.ofContDiffMapSupportedIn
      ⟨Y, hY, fun x hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hYK h))⟩
  have hYbcoe : (Yb : X → V →L[ℝ] V) = Y := by
    dsimp only [Yb]
    rw [NormedContDiffMapSupportedIn.coe_ofContDiffMapSupportedIn]
    rfl
  have hYb : Yb ∈ compatibleDirections σ J :=
    (mem_compatibleDirections σ J Yb).2 (by simpa only [hYbcoe] using hYJ)
  let v : compatibleDirections (k := k) (K := K) σ J := ⟨Yb, hYb⟩
  refine ⟨compatibleParameterAction hu hw σ J v, ?_, subset_closure ⟨v, rfl⟩⟩
  change supportedAction hu hw Yb =ᵐ[μ] fun z ↦ Y (u z) (w z)
  simpa only [hYbcoe] using coeFn_supportedAction hu hw Yb

/-- A fixed compact time interval and spatial support for the Banach parameters. -/
def timeParameterSupport (a b : ℝ) (L : Compacts V) : Compacts (ℝ × V) :=
  ⟨Icc a b ×ˢ (L : Set V), isCompact_Icc.prod L.isCompact⟩

/-- A spatial cutoff which is one along the map gives exact lifts for every
compatible `Cᵏ` test supported in the prescribed time interval. -/
theorem exact_lift_timeSupported_of_cutoff
    {v : S → ℝ × V} (hv : Continuous v) (σ : SymplecticForm V)
    (J : ℝ × V → AlmostComplexStructure V) (a b : ℝ) (L : Compacts V)
    {ρ : V → ℝ} (hρ : ContDiff ℝ k ρ) (hρL : tsupport ρ ⊆ L)
    (hρone : ∀ z, ρ (v z).2 = 1)
    {Y : ℝ × V → V →L[ℝ] V} (hY : ContDiff ℝ k Y)
    (hYtime : tsupport Y ⊆ Icc a b ×ˢ univ)
    (hYJ : ∀ x, (Y x : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J x)) :
    ∃ y : Lp V p μ, y =ᵐ[μ] (fun z ↦ Y (v z) (w z)) ∧
      y ∈ closure (range (compatibleParameterAction (k := k)
        (K := timeParameterSupport a b L) hv hw σ J)) := by
  let Z : ℝ × V → V →L[ℝ] V := fun x ↦ ρ x.2 • Y x
  have hZ : ContDiff ℝ k Z := (hρ.comp contDiff_snd).smul hY
  have hZL : tsupport Z ⊆ Prod.snd ⁻¹' (L : Set V) := by
    apply closure_minimal _ (L.isCompact.isClosed.preimage continuous_snd)
    intro x hx
    by_contra hnot
    have hzero : ρ x.2 = 0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hnot (hρL h))
    exact hx (by simp [Z, hzero])
  have hZK : tsupport Z ⊆ timeParameterSupport a b L := by
    intro x hx
    exact ⟨(hYtime (tsupport_smul_subset_right (fun x : ℝ × V ↦ ρ x.2) Y hx)).1,
      hZL hx⟩
  have hZJ (x : ℝ × V) : (Z x : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J x) :=
    Submodule.smul_mem _ _ (hYJ x)
  obtain ⟨y, hy, hclosure⟩ := exact_lift_supportedCompatible hv hw σ J hZ hZK hZJ
  refine ⟨y, ?_, hclosure⟩
  simpa only [Z, hρone, one_smul] using hy

/-- The compact support can be chosen from the spatial compact set alone, uniformly
for every map and every `Lᵖ` factor with that spatial image. Thus the Banach parameter
domain can be fixed before the state or strip is chosen. -/
theorem exists_uniform_timeSupported_parameterApproximation
    (σ : SymplecticForm V) (J : ℝ × V → AlmostComplexStructure V) (a b : ℝ)
    {C : Set V} (hC : IsCompact C) :
    ∃ L : Compacts V, ∀ (v : S → ℝ × V) (hv : Continuous v),
      (∀ z, (v z).2 ∈ C) → ∀ (w : S → V) (hζ : MemLp w p μ),
      ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ k Y →
      tsupport Y ⊆ Icc a b ×ˢ univ →
      (∀ x, (Y x : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J x)) →
      ∃ y : Lp V p μ, y =ᵐ[μ] (fun z ↦ Y (v z) (w z)) ∧
        y ∈ closure (range (compatibleParameterAction (k := k)
          (K := timeParameterSupport a b L) hv hζ σ J)) := by
  obtain ⟨ρ, hρ, -, hρone, hρc, -⟩ :=
    hC.exists_contDiff_cutoff isOpen_univ (subset_univ C)
  refine ⟨⟨tsupport ρ, hρc.isCompact⟩, fun v hv hvC w hζ Y hY hYtime hYJ ↦ ?_⟩
  exact exact_lift_timeSupported_of_cutoff hζ hv σ J a b _
    (hρ.of_le (by exact_mod_cast le_top)) Subset.rfl
    (fun z ↦ interior_subset (hρone (hvC z))) hY hYtime hYJ

/-- The approximation premise is discharged by a single supported `Cᵏ` Banach
space whenever the spatial image lies in a compact set and the strip factor `w`
is `Lᵖ`. All time-supported tests have exact lifts. No density premise is assumed. -/
theorem exists_timeSupported_parameterApproximation
    {v : S → ℝ × V} (hv : Continuous v) (σ : SymplecticForm V)
    (J : ℝ × V → AlmostComplexStructure V) (a b : ℝ)
    {C : Set V} (hC : IsCompact C) (hvC : ∀ z, (v z).2 ∈ C) :
    ∃ L : Compacts V, ∀ Y : ℝ × V → V →L[ℝ] V, ContDiff ℝ k Y →
      tsupport Y ⊆ Icc a b ×ˢ univ →
      (∀ x, (Y x : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J x)) →
      ∃ y : Lp V p μ, y =ᵐ[μ] (fun z ↦ Y (v z) (w z)) ∧
        y ∈ closure (range (compatibleParameterAction (k := k)
          (K := timeParameterSupport a b L) hv hw σ J)) := by
  obtain ⟨L, hL⟩ := exists_uniform_timeSupported_parameterApproximation
    (S := S) (μ := μ) (p := p) (k := k) σ J a b hC
  exact ⟨L, hL v hv hvC w hw⟩

end JainFirst.UREG
