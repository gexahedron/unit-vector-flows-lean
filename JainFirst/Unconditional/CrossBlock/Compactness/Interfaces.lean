module

public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
public import JainFirst.Unconditional.CrossBlock.Mass.Reduction
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
public import JainFirst.StripBubbleEnergy
public import JainFirst.HolomorphicDiscEnergyGap
public import JainFirst.CompactnessPunctureLimit
public import JainFirst.StableExtractionSphere
public import JainFirst.BoundaryBootstrapRemoval
public import JainFirst.StableExtraction2Disc
public import JainFirst.StripBubbleLocalSphere
public import JainFirst.StripBubble4Rescaling
public import JainFirst.NativeStripDensityBound
public import JainFirst.HomogeneousStripClosedLimit
public import JainFirst.HomogeneousStripFilledLimit
public import JainFirst.StripNativeConcentration
public import JainFirst.HomogeneousStripConcentration
public import JainFirst.NativeStripSmallWindowCollapse
public import JainFirst.HomogeneousStripCompactMass
public import JainFirst.Floer.NativeStripSelectedProfiles
public import JainFirst.StripLevelsMatching
public import JainFirst.NativeStripNeckMatching
import all JainFirst.CompactnessG3aPlanes
import all JainFirst.HolomorphicEnergyGap
import all JainFirst.CompactnessG3cPunctureGradient
import all JainFirst.CompactnessPunctureLimit
import all JainFirst.HolomorphicDiscEnergyGap

/-!
# Exported statements of the confined compactness packages

Package P0 of `research/agents/cross_block_bubbles/compactness/PLAN.md`. For every package P1–P9 this file states
the acceptance statements of PLAN §3 as `def … : Prop`. **Nothing is proved here.**

Use (PLAN §3, "Parallel development"): a downstream package may take an upstream `…Statement` as a hypothesis only
until the upstream theorem exists; it is closed only when that hypothesis is discharged by the upstream theorem.

Conventions.

* "= base + Δ" statements are the base statement verbatim with the binders of PLAN §3 added. Compactness of the
  target and of the label carriers is removed; `IsClosed` of the labels, a compact region `K` with
  `(hK : IsCompact K)`, and the confinement `∀ n, range (u n).map ⊆ K` (or a pointwise `MapsTo … K`) are added.
* A new conclusion "values in `K`" is placed after the base conjuncts about the same witness and before any inner
  existential of the base conclusion; otherwise it is the last conjunct.
* Where a base statement names a compact window `K`, it is renamed `K'` here, `K` being the compact target region.
* Unused binders of a `Prop` are written with a leading underscore.
* The typeclass context is the variable block (V) of PLAN §3, except the two removal-of-singularities statements
  (P2 interior update, P3 boundary filling and disc), which keep the base context `[TopologicalSpace M] [T2Space M]`
  so that the strip fillings can apply them to `OnePoint ℂ × M`.
* The shared structure `ConfinedSelectedStripProfile` (P6, used by P8) is defined here, because the exported
  statement of P6 mentions it. Package P6 must use this definition and not define another one.

The final section is the `import all` access test of PLAN §1.3 (each private helper reused by the later packages is
named once). This file imports five sources `all`; this is safe for importers, since `import all` is not
transitive (see `research/agents/cross_block_bubbles/compactness/P0/STATE.md`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace StripCompactness

set_option autoImplicit false
set_option maxSynthPendingDepth 16
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000
set_option linter.unusedSectionVars false

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "U" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

/-! ## Statements on a metric target (variable block V) -/

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [SecondCountableTopology M]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M}

/-! ### P1 — area gaps for curves in `K` -/

/-- P1, `exists_pos_frozen_sphere_energy_gap_confined` (= StripBubbleEnergy:185 + Δ). -/
def FrozenSphereGapConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ (D : StripData form) {e : M → W} (_hemb : IsEmbedding e) (_he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (_hK : IsCompact K),
    ∃ δ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ u : HolomorphicSphere (D.complexStructure.freezeSmooth t),
      (∀ x, u.val x ∈ K) → (∃ x y, u.val x ≠ u.val y) → δ ≤ u.area form

/-- P1, `exists_pos_disc_area_gap_confined` (= HolomorphicDiscEnergyGap:171 + Δ), for a label carrier `N₀`. -/
def DiscAreaGapConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {J : SmoothAlmostComplexStructure I M} (_hJ : form.Tames J) {hω : form.IsNondegenerate}
    {i : N₀ → M} (_hL : hω.IsLagrangianEmbedding I₀ i) (_hC : IsClosed (range i))
    {e : M → W} (_hemb : IsEmbedding e) (_he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (_hK : IsCompact K),
    ∃ ε > (0 : ℝ), ∀ ⦃u : ℂ → M⦄, ContMDiffOn Iℂ I 3 u (closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, mfderiv Iℂ I u z Complex.I = J (u z) (mfderiv Iℂ I u z (1 : ℂ))) →
      MapsTo u (sphere 0 1) (range i) → MapsTo u (closedBall 0 1) K →
      (¬ ∃ x, EqOn u (fun _ ↦ x) (closedBall 0 1)) →
      ε ≤ ∫ z in closedBall (0 : ℂ) 1, boundaryAreaDensity form u (closedBall 0 1) z

/-- P1, `HolomorphicDisc.le_area_of_gap_confined` (= UniformDiscEnergyGap:92 + Δ): a disc gap for maps in `K`
bounds the area of a nonconstant holomorphic disc with values in `K`. -/
def DiscLeAreaOfGapConfinedStatement : Prop :=
  ∀ {J : SmoothAlmostComplexStructure I M} {L K : Set M} {ε : ℝ},
    (∀ ⦃u : ℂ → M⦄, ContMDiffOn Iℂ I 3 u (closedBall 0 1) →
      (∀ z ∈ ball (0 : ℂ) 1, mfderiv Iℂ I u z Complex.I = J (u z) (mfderiv Iℂ I u z (1 : ℂ))) →
      MapsTo u (sphere 0 1) L → MapsTo u (closedBall 0 1) K →
      (¬ ∃ x, EqOn u (fun _ ↦ x) (closedBall 0 1)) →
      ε ≤ ∫ z in closedBall (0 : ℂ) 1, boundaryAreaDensity form u (closedBall 0 1) z) →
    ∀ (u : HolomorphicDisc I L J), MapsTo u.val (closedBall 0 1) K → u.val.Nonconstant →
      ε ≤ u.val.area form

/-! ### P2 — interior removal of singularities (sphere form; the update is in section `Removal`) -/

/-- P2, `exists_holomorphicSphere_of_finite_area_plane_confined` (= StableExtractionSphere:34 + Δ). -/
def HolomorphicSphereOfPlaneConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {e : M → W} (_hemb : IsEmbedding e) (_he : ContMDiff I 𝓘(ℝ, W) ∞ e) {K : Set M} (_hK : IsCompact K)
    (_hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M} (_hJ : form.Tames J) {u : ℂ → M}
    (_hu : ContMDiff Iℂ I 3 u)
    (_hcr : ∀ z, mfderiv Iℂ I u z Complex.I = J (u z) (mfderiv Iℂ I u z (1 : ℂ)))
    (_harea : Integrable (boundaryAreaDensity form u univ)) (_huK : ∀ z, u z ∈ K),
    ∃ s : HolomorphicSphere J,
      (∀ z : ℂ, s.val (z : OnePoint ℂ) = u z) ∧
      s.area form = ∫ z : ℂ, boundaryAreaDensity form u univ z ∧
      Tendsto u (cocompact ℂ) (𝓝 (s.val OnePoint.infty)) ∧ ∀ x, s.val x ∈ K

/-! ### P4 — Hofer bubbles and the local first bubble (G1) -/

/-- Conclusion shape of the confined local first bubble (general target): `CylindricalLocalBubble`
(Mass/Reduction.lean:81) with `Xₘ D`, `nativeForm D`, `A` replaced by `M`, `form`, `P`, and without the leading
`IsCompact K →`. -/
def ConfinedLocalBubble (P : StripData form) (L₀ L₁ K : Set M) : Prop :=
  ∀ {input output : HamiltonianChord P L₀ L₁} (v : ℕ → Strip P input output) {B : ℝ},
    (∀ n, (v n).energy ≤ B) → (∀ n, range (v n).map ⊆ K) →
    ∀ {z : ℂ} {χ : ℝ}, 0 < χ →
    (∀ r > (0 : ℝ), ∀ᶠ n in atTop, χ ≤ ∫ w in ball z r ∩ complexStrip, (v n).complexDensity w) →
    ∀ {U' : Set ℂ}, MeasurableSet U' → U' ∈ 𝓝 z → ∀ {C : ℝ},
    (∀ᶠ n in atTop, ∫ w in U', (v n).complexDensity w ≤ C) →
    (∃ s : HolomorphicSphere (P.complexStructure.freezeSmooth z.im),
        (∃ x y, s.val x ≠ s.val y) ∧ s.area form ≤ C) ∨
      (z.im = 0 ∧ ∃ d : HolomorphicDisc I L₀ (P.complexStructure.freezeSmooth 0),
        d.val.Nonconstant ∧ d.val.area form ≤ C) ∨
      (z.im = 1 ∧ ∃ d : HolomorphicDisc I L₁ (P.complexStructure.freezeSmooth 1),
        d.val.Nonconstant ∧ d.val.area form ≤ C)

/-- P4, `confinedLocalBubble` (acceptance statement G1): confined local first bubble, zero Hamiltonian. -/
def ConfinedLocalBubbleStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ (P : StripData form) (hω : form.IsSymplectic) {e : M → W} (_he : IsEmbedding e)
    (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁)
    (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0) {K : Set M} (_hK : IsCompact K),
    ConfinedLocalBubble P L₀ L₁ K

/-- P4, `exists_sphere_of_native_infinite_boundary_distances_local_mass_confined`
(= StripBubbleLocalSphere:45 + Δ; output also `∀ x, s.val x ∈ K`). -/
def LocalSphereConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {P : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
    (_hω : form.IsSymplectic) {e : M → W} (_he : IsEmbedding e) (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (_hK : IsCompact K)
    (u : ℕ → Strip P input output) (_hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (_huK : ∀ n, range (u n).map ⊆ K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} {z₀ : ℂ}
    (_hc : Tendsto c atTop (𝓝 z₀))
    (_hb : Tendsto (fun n ↦ (c n).im / ε n) atTop atTop)
    (_ht : Tendsto (fun n ↦ (1 - (c n).im) / ε n) atTop atTop)
    (_hε : ∀ n, 0 < ε n) (_hε₀ : Tendsto ε atTop (𝓝 0))
    (_hR : Tendsto R atTop atTop)
    (_hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip y‖ ≤ 2)
    {U' : Set ℂ} (_hU : MeasurableSet U') (_hnear : U' ∈ 𝓝 z₀)
    {A : ℝ} (_hA : ∀ᶠ n in atTop, ∫ z in U', (u n).complexDensity z ≤ A),
    ∃ s : HolomorphicSphere (P.complexStructure.freezeSmooth z₀.im),
      (∃ x y, s.val x ≠ s.val y) ∧ s.area form ≤ A ∧ (∀ x, s.val x ∈ K) ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        TendstoLocallyUniformly (fun n ↦ e ∘ (u (σ n)).complexMap ∘
          StableExtraction.planeRescale (c (σ n)) (ε (σ n)))
          (fun z : ℂ ↦ e (s.val (z : OnePoint ℂ))) atTop ∧
        ∀ p k, TendstoLocallyUniformlyOn
          (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ (u (σ n)).complexMap ∘
            StableExtraction.planeRescale (c (σ n)) (ε (σ n))))
          (iteratedFDeriv ℝ k (fun z : ℂ ↦ extChartAt I p (s.val (z : OnePoint ℂ))))
          atTop ((fun z : ℂ ↦ s.val (z : OnePoint ℂ)) ⁻¹' (extChartAt I p).source)

/-- P4, `exists_disc_of_native_finite_boundary_distance_confined` (= StripBubble4Rescaling:41 + Δ, for a label
carrier `N₀` without `CompactSpace`; output also `MapsTo d.val (closedBall 0 1) K`). -/
def LocalDiscConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {P : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
    (hω : form.IsSymplectic) {e : M → W} (_he : IsEmbedding e)
    (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j : N₀ → M}
    (_hL : hω.2.IsLagrangianEmbedding I₀ j) (_hC : IsClosed (range j)) (upper : Bool)
    (_hlabel : (if upper then L₁ else L₀) = range j)
    {J₀ : SmoothAlmostComplexStructure I M}
    (_hfixed : P.complexStructure.freezeSmooth (if upper then 1 else 0) = J₀)
    {K : Set M} (_hK : IsCompact K)
    (u : ℕ → Strip P input output) (_hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (_huK : ∀ n, range (u n).map ⊆ K)
    {c : ℕ → ℂ} {ε R : ℕ → ℝ} (_hc : ∀ n, c n ∈ complexStrip)
    (_hε : ∀ n, 0 < ε n) (_hε₀ : Tendsto ε atTop (𝓝 0))
    (_hR : Tendsto R atTop atTop) {b : ℝ} (_hb : 0 ≤ b)
    (_hgap : Tendsto (fun n ↦ (if upper then 1 - (c n).im else (c n).im) / ε n)
      atTop (𝓝 b))
    (_hscale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip y‖ ≤ 2)
    {A : ℝ} (_hA : ∀ n, (u n).energy ≤ A),
    ∃ d : HolomorphicDisc I (range j) J₀,
      d.val.Nonconstant ∧ d.val.area form ≤ A ∧ MapsTo d.val (closedBall 0 1) K ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        Tendsto (fun m ↦ |ε (σ m)| * ((m : ℝ) + 1)) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ ∫ z in boundaryAffine upper (c (σ m)).re (ε (σ m)) ''
          (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)), (u (σ m)).complexDensity z)
          atTop (𝓝 (d.val.area form)) ∧
        ∀ m, IsCompact (boundaryAffine upper (c (σ m)).re (ε (σ m)) ''
          (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)))

/-- P4 (DensityBound.lean, input of P5b), `exists_nativeComplexDensity_le_gradient_sq_confined`
(= NativeStripDensityBound:38 + Δ; the constant is uniform over strips with values in `K`). -/
def DensityBoundConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {P : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
    {e : M → W} (_he : IsEmbedding e) (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0) {K : Set M} (_hK : IsCompact K),
    ∃ C > (0 : ℝ), ∀ (u : Strip P input output), range u.map ⊆ K → ∀ z : ℂ,
      u.complexDensity z ≤ C * ‖fderivWithin ℝ (e ∘ u.complexMap) complexStrip z‖ ^ 2

/-- P4, `exists_native_blowup_centers_of_concentrated_mass_confined` (= NativeStripDensityBound:74 + Δ). -/
def BlowupCentersConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {P : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
    {e : M → W} (_he : IsEmbedding e) (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0) {K : Set M} (_hK : IsCompact K)
    (u : ℕ → Strip P input output) (_huK : ∀ n, range (u n).map ⊆ K)
    {δ : ℝ} (_hδ : 0 < δ) {z₀ : ℂ}
    (_hmass : ∀ r > 0, ∀ᶠ n in atTop,
      δ ≤ ∫ z in ball z₀ r ∩ complexStrip, (u n).complexDensity z),
    ∃ (σ : ℕ → ℕ) (z : ℕ → ℂ), StrictMono σ ∧ (∀ n, z n ∈ complexStrip) ∧
      Tendsto z atTop (𝓝 z₀) ∧ Tendsto (fun n ↦
        ‖fderivWithin ℝ (e ∘ (u (σ n)).complexMap) complexStrip (z n)‖) atTop atTop

/-! ### P5a — strip-limit regularity -/

/-- P5a, `homogeneousStrip_limit_closed_smooth_closedLabels` (= HomogeneousStripClosedLimit:170 with
`[CompactSpace N₀] [CompactSpace N₁]` removed and `(hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)` added; no `K`). -/
def ClosedSmoothClosedLabelsStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {P : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
    {e : M → W} (_he : Isometry e) (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsNondegenerate) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (_hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁) (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (u : ℕ → Strip P input output) (_hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (Z : Finset ℂ) {v : ℂ → M}
    (_hv : ContinuousOn v (complexStrip \ (Z : Set ℂ)))
    (_hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ (Z : Set ℂ)))
    (_hgrad : ∀ K', IsCompact K' → K' ⊆ complexStrip \ (Z : Set ℂ) → ∃ C, ∀ n, ∀ z ∈ K',
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C),
    let S := complexStrip \ (Z : Set ℂ)
    let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)
    ContMDiffOn Iℂ I ∞ v S ∧
    (∀ z ∈ S, mfderivWithin Iℂ I v S z Complex.I =
      P.complexStructure.freezeSmooth z.im (v z)
        (mfderivWithin Iℂ I v S z (1 : ℂ))) ∧
    (∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ (u n).complexMap))
      (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop (Ω ∩ v ⁻¹' (extChartAt I p).source))

/-- P5a, `exists_homogeneousStrip_filled_limit_confined` (= HomogeneousStripFilledLimit:111 + Δ; output also
`∀ z ∈ complexStrip, w z ∈ K`). -/
def FilledLimitConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {P : StripData form} {L₀ L₁ : Set M}
    {e : M → W} (_he : IsSmoothEmbedding I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁) (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    {K : Set M} (_hK : IsCompact K)
    (Z : Finset ℂ) (_hZS : (Z : Set ℂ) ⊆ complexStrip) {v : ℂ → M}
    (_hv : ContMDiffOn Iℂ I ∞ v (complexStrip \ (Z : Set ℂ)))
    (_hCR : ∀ z ∈ complexStrip \ (Z : Set ℂ),
      mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z Complex.I =
        P.complexStructure.freezeSmooth z.im (v z)
          (mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z (1 : ℂ)))
    (_htrace₀ : ∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 0 → v z ∈ L₀)
    (_htrace₁ : ∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 1 → v z ∈ L₁)
    (_harea : IntegrableOn (boundaryAreaDensity form v univ) (U \ (Z : Set ℂ)))
    (_hvK : ∀ z ∈ complexStrip \ (Z : Set ℂ), v z ∈ K),
    ∃ w : ℂ → M, EqOn w v (Z : Set ℂ)ᶜ ∧ ContMDiffOn Iℂ I ∞ w complexStrip ∧
      (∀ z ∈ complexStrip,
        mfderivWithin Iℂ I w complexStrip z Complex.I = P.complexStructure.freezeSmooth z.im
          (w z) (mfderivWithin Iℂ I w complexStrip z (1 : ℂ))) ∧
      (∀ z : ℂ, z.im = 0 → w z ∈ L₀) ∧ (∀ z : ℂ, z.im = 1 → w z ∈ L₁) ∧
      IntegrableOn (boundaryAreaDensity form w complexStrip) complexStrip ∧
      (∫ z in complexStrip, boundaryAreaDensity form w complexStrip z) =
        ∫ z in U \ (Z : Set ℂ), boundaryAreaDensity form v univ z ∧
      ∀ z ∈ complexStrip, w z ∈ K

/-! ### P5b — concentration -/

/-- P5b, `exists_native_concentration_cost_confined` (= StripNativeConcentration:125 + Δ). -/
def ConcentrationCostConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {P : StripData form} {L₀ L₁ : Set M}
    (hω : form.IsSymplectic) {e : M → W} (_he : IsEmbedding e) (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁) (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0) {K : Set M} (_hK : IsCompact K),
    ∃ δ > (0 : ℝ), ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      (∀ n, range (u n).map ⊆ K) →
      ∀ {z : ℕ → ℂ} {z₀ : ℂ}, (∀ n, z n ∈ complexStrip) → z₀ ∈ complexStrip →
      Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun n ↦ ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip (z n)‖)
        atTop atTop →
      ∀ r > 0, ∀ᶠ n in atTop, δ ≤ ∫ w in ball z₀ r ∩ complexStrip, (u n).complexDensity w

/-- P5b, `exists_homogeneousStrip_concentration_subseq_confined` (= HomogeneousStripConcentration:41 + Δ; output
also `∀ z ∈ complexStrip \ ↑Z, v z ∈ K`). -/
def ConcentrationSubseqConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {P : StripData form} {L₀ L₁ : Set M}
    (hω : form.IsSymplectic) {e : M → W} (_he : Isometry e) (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁) (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0) {K : Set M} (_hK : IsCompact K),
    ∃ δ > (0 : ℝ), ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      (∀ n, range (u n).map ⊆ K) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → M),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        ContinuousOn v (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop
          (complexStrip \ ↑Z) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 0 → v z ∈ L₀) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 1 → v z ∈ L₁) ∧
        (∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑Z →
          ∃ C, ∀ n, ∀ z ∈ K',
            ‖fderivWithin ℝ (e ∘ (u (σ n)).complexMap) complexStrip z‖ ≤ C) ∧
        ∀ z ∈ complexStrip \ ↑Z, v z ∈ K

/-- P5b, `exists_nativeStrip_smallWindow_collapse_confined` (= NativeStripSmallWindowCollapse:60 + Δ; output also
`q ∈ K`). -/
def SmallWindowCollapseConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {P : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
    {e : M → W} (_he : Isometry e) (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁) (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    {K : Set M} (_hK : IsCompact K)
    (u : ℕ → Strip P input output) (_hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (_huK : ∀ n, range (u n).map ⊆ K)
    {A R : ℝ} (_hA : ∀ n, (u n).energy ≤ A) (_hR : 0 < R)
    (_hmass : Tendsto (fun n ↦ ∫ z in (complexStrip ∩ closedBall 0 R),
      (u n).complexDensity z) atTop (𝓝 0)),
    ∃ (σ : ℕ → ℕ) (q : M), StrictMono σ ∧
      TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) (fun _ ↦ q) atTop
        (complexStrip ∩ ball 0 R) ∧ q ∈ K

/-- P5b, `tendsto_nativeCompactMass_of_homogeneous_jets_confined` (= HomogeneousStripCompactMass:38 + Δ; the base
window `K` is `K'` here). -/
def CompactMassConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {P : StripData form} {L₀ L₁ : Set M} {input output : HamiltonianChord P L₀ L₁}
    {e : M → W} (_he : IsEmbedding e) (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {K : Set M} (_hK : IsCompact K)
    (u : ℕ → Strip P input output) (_hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (_huK : ∀ n, range (u n).map ⊆ K)
    (Z : Finset ℂ) {v : ℂ → M}
    (_hv : ContMDiffOn Iℂ I ∞ v ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z))
    (_hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z))
    (_hjets : ∀ p : M, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ 1 (extChartAt I p ∘ (u n).complexMap))
      (iteratedFDeriv ℝ 1 (extChartAt I p ∘ v)) atTop
        (({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z) ∩ v ⁻¹' (extChartAt I p).source))
    {K' : Set ℂ} (_hK' : IsCompact K') (_hKS : K' ⊆ complexStrip \ ↑Z)
    (_hgrad : ∃ B, ∀ n, ∀ z ∈ K',
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ B),
    Tendsto (fun n ↦ ∫ z in K', (u n).complexDensity z) atTop
      (𝓝 (∫ z in K' ∩ ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z),
        boundaryAreaDensity form v univ z))

/-! ### P6 — strip realization, principal level, selected profiles -/

/-- P6, `exists_homogeneousStrip_of_filled_limit` (new zero-Hamiltonian realization lemma, replacing
NativeStripLimitRealization:62). -/
def StripOfFilledLimitStatement : Prop :=
  ∀ (P : StripData form) (_hω : form.IsSymplectic) (_hH : ∀ t x, P.hamiltonian (t, x) = 0)
    {K : Set M} (_hK : IsCompact K) {L₀ L₁ : Set M} (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hdisc : IsDiscrete (L₀ ∩ L₁)) {v : ℂ → M} (_hv : ContMDiffOn Iℂ I ∞ v complexStrip)
    (_hCR : ∀ z ∈ complexStrip,
      mfderivWithin Iℂ I v complexStrip z Complex.I =
        P.complexStructure.freezeSmooth z.im (v z) (mfderivWithin Iℂ I v complexStrip z (1 : ℂ)))
    (_hv₀ : ∀ z : ℂ, z.im = 0 → v z ∈ L₀) (_hv₁ : ∀ z : ℂ, z.im = 1 → v z ∈ L₁)
    (_harea : IntegrableOn (boundaryAreaDensity form v complexStrip) complexStrip)
    (_hw : ∀ ε > 0, ∃ R : ℝ, ∀ s : ℝ, R ≤ |s| → ∀ t ∈ Icc (0 : ℝ) 1,
      dist (v ((s : ℂ) + t • Complex.I)) (v (s : ℂ)) < ε)
    (_hvK : ∀ z ∈ complexStrip, v z ∈ K),
    ∃ (input output : HamiltonianChord P L₀ L₁) (u : Strip P input output),
      (∀ z ∈ complexStrip, u.complexMap z = v z) ∧
      (∀ z ∈ U, u.complexDensity z = boundaryAreaDensity form v complexStrip z) ∧
      u.energy = ∫ z in U, boundaryAreaDensity form v complexStrip z ∧ range u.map ⊆ K

/-- P6, `exists_homogeneousStrip_principal_level_confined` (the waist of the extraction). -/
def PrincipalLevelConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ (P : StripData form) (hω : form.IsSymplectic) {e : M → W} (_he : Isometry e)
    (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁)
    (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0) (_hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (_hK : IsCompact K),
    ∃ δ > (0 : ℝ), ∀ {input output : HamiltonianChord P L₀ L₁} (u : ℕ → Strip P input output) {A : ℝ},
      (∀ n, (u n).energy ≤ A) → (∀ n, range (u n).map ⊆ K) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (input' output' : HamiltonianChord P L₀ L₁)
        (v : Strip P input' output'),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v.complexMap atTop
          (complexStrip \ ↑Z) ∧
        (∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K',
          ‖fderivWithin ℝ (e ∘ (u (σ n)).complexMap) complexStrip z‖ ≤ C) ∧
        v.energy ≤ A ∧ range v.map ⊆ K ∧
        ∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑Z →
          Tendsto (fun n ↦ ∫ z in K', (u (σ n)).complexDensity z) atTop
            (𝓝 (∫ z in K', v.complexDensity z))

/-- P6: a filled native level of one particular original translated sequence, zero Hamiltonian, no
`CompactSpace` in scope. The fields of `NativeSelectedStripProfile` (Floer/NativeStripSelectedProfiles:39–67)
without `straightened_convergence`, and with `embedded_gradient` on the shifted actual maps
`((u n).longitudinalShift (c n)).complexMap`. Shared by P6 and P8; P6 must not define another copy. -/
structure ConfinedSelectedStripProfile {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : StripData form} {L₀ L₁ : Set M} (e : M → W)
    {sourceInput sourceOutput : HamiltonianChord P L₀ L₁}
    (u : ℕ → Strip P sourceInput sourceOutput) (c : ℕ → ℝ) (χ : ℝ) where
  /-- The input chord of the profile. -/
  input : HamiltonianChord P L₀ L₁
  /-- The output chord of the profile. -/
  output : HamiltonianChord P L₀ L₁
  /-- The limit strip. -/
  strip : Strip P input output
  /-- The remaining point concentrations, in the shifted coordinates. -/
  concentration : Finset ℂ
  concentration_subset : ↑concentration ⊆ complexStrip
  essential : concentration.Nonempty ∨ strip.Nonstationary
  /-- The window radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  window_mass : ∀ᶠ n in atTop, χ ≤ (u n).longitudinalWindowMass (c n) radius
  concentration_mass : ∀ z ∈ concentration, ∀ r > 0, ∀ᶠ n in atTop, χ ≤
    ∫ w in affineFootprint (c n : ℂ) 1 (ball z r ∩ complexStrip), (u n).complexDensity w
  convergence : TendstoLocallyUniformlyOn (fun n ↦ ((u n).longitudinalShift (c n)).complexMap)
    strip.complexMap atTop (complexStrip \ ↑concentration)
  embedded_gradient : ∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑concentration →
    ∃ B, ∀ n, ∀ z ∈ K',
      ‖fderivWithin ℝ (e ∘ ((u n).longitudinalShift (c n)).complexMap) complexStrip z‖ ≤ B
  compact_mass : ∀ K', IsCompact K' → K' ⊆ complexStrip \ ↑concentration →
    Tendsto (fun n ↦ ∫ z in affineFootprint (c n : ℂ) 1 K', (u n).complexDensity z)
      atTop (𝓝 (∫ z in K', strip.complexDensity z))

/-- P6, `exists_confined_selected_profiles` (= Floer/NativeStripSelectedProfiles:131 with the confined gap `hGap`
for strips with values in `K`, the confinement of the sequence, and `ConfinedSelectedStripProfile`). -/
def SelectedProfilesConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ (P : StripData form) (hω : form.IsSymplectic) {e : M → W} (_he : Isometry e)
    (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁)
    (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0) (_hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (_hK : IsCompact K) {δ : ℝ} (_hδ : 0 < δ)
    (_hGap : ∀ {input output : HamiltonianChord P L₀ L₁} (w : Strip P input output),
      range w.map ⊆ K → w.Nonstationary → δ ≤ w.energy),
    ∃ χ > (0 : ℝ), ∀ {input output : HamiltonianChord P L₀ L₁}
      (u : ℕ → Strip P input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      (∀ n, range (u n).map ⊆ K) →
      ∃ (N : ℕ) (σ : ℕ → ℕ) (c : Fin N → ℕ → ℝ), StrictMono σ ∧ (N : ℝ) * χ ≤ A ∧
        (∀ i j, i < j → Tendsto (fun n ↦ c j n - c i n) atTop atTop) ∧
        (∀ᶠ n in atTop, StrictMono (fun i ↦ c i n)) ∧
        (∀ i, Nonempty (ConfinedSelectedStripProfile e (u ∘ σ) (c i) χ)) ∧
        ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
          (∀ i, R ≤ |s - c i n|) → (u (σ n)).longitudinalWindowMass s 2 < ε

/-! ### P7 — necks and the confined analytic gap -/

/-- P7, `confined_neck_chords_match_of_local_mass` (= NativeStripNeckMatching:40, zero Hamiltonian: plain slices
instead of straightened ones, `IsDiscrete (L₀ ∩ L₁)`, closed labels, confinement). -/
def NeckChordsMatchConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ (P : StripData form) {e : M → W} (_he : Isometry e) (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁)
    (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0) (_hDisc : IsDiscrete (L₀ ∩ L₁))
    {K : Set M} (_hK : IsCompact K) {input output : HamiltonianChord P L₀ L₁}
    (g h : HamiltonianChord P L₀ L₁)
    (u : ℕ → Strip P input output) {A : ℝ} (_hA : ∀ n, (u n).energy ≤ A)
    (_huK : ∀ n, range (u n).map ⊆ K)
    (a b : ℕ → ℝ) (_hab : ∀ᶠ n in atTop, a n ≤ b n)
    (_hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n),
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε)
    (_hstart : Tendsto (fun n ↦ (u n).slice (a n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval (g.val chordStart))))
    (_hfinish : Tendsto (fun n ↦ (u n).slice (b n)) atTop
      (𝓝 (ContinuousMap.const ChordInterval (h.val chordStart)))),
    g = h ∧ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ Icc (a n) (b n), ∀ t : ChordInterval,
      dist ((u n).slice s t) (g.val chordStart) < ε

/-- P7, `eventually_stationary_of_all_windows_small_confined` (= NativeStripAnalyticEnergyGap:105, zero
Hamiltonian, transversality in place of the chord-flow nondegeneracy, closed labels, confinement). -/
def StationaryOfWindowsSmallConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ (P : StripData form) {e : M → W} (_he : Isometry e) (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁)
    (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (_hT : ∀ a b, j₀ a = j₁ b →
      IsCompl (LinearMap.range (mfderiv I₀ I j₀ a).toLinearMap)
        (LinearMap.range (mfderiv I₁ I j₁ b).toLinearMap))
    {K : Set M} (_hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁} (u : ℕ → Strip P input output)
    {A : ℝ} (_hA : ∀ n, (u n).energy ≤ A) (_huK : ∀ n, range (u n).map ⊆ K)
    (_hMass : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ s : ℝ,
      (∫ z in affineFootprint (s : ℂ) 1 (complexStrip ∩ closedBall 0 2),
        (u n).complexDensity z) < ε),
    ∀ᶠ n in atTop, ¬(u n).Nonstationary

/-- P7, `exists_confined_analytic_energyGap`: confined nonstationary energy gap. -/
def ConfinedAnalyticGapStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ (P : StripData form) (hω : form.IsSymplectic) {e : M → W} (_he : Isometry e)
    (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁)
    (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (_hT : ∀ a b, j₀ a = j₁ b →
      IsCompl (LinearMap.range (mfderiv I₀ I j₀ a).toLinearMap)
        (LinearMap.range (mfderiv I₁ I j₁ b).toLinearMap))
    {K : Set M} (_hK : IsCompact K),
    ∃ η > (0 : ℝ), ∀ (input output : HamiltonianChord P L₀ L₁) (u : Strip P input output),
      range u.map ⊆ K → u.Nonstationary → η ≤ u.energy

/-! ### P8 — cuts and the retained chain (G2) -/

/-- P8, `confinedChainExtraction` (acceptance statement G2): confined retained-chain extraction, zero Hamiltonian,
finitely many transverse chords. -/
def ConfinedChainExtractionStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ (P : StripData form) (hω : form.IsSymplectic) {e : M → W} (_he : Isometry e)
    (_he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (_hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    {L₀ L₁ : Set M} (_hL₀ : L₀ = range j₀) (_hL₁ : L₁ = range j₁)
    (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hH : ∀ t x, P.hamiltonian (t, x) = 0)
    (_hFinite : Finite (HamiltonianChord P L₀ L₁))
    (_hT : ∀ a b, j₀ a = j₁ b →
      IsCompl (LinearMap.range (mfderiv I₀ I j₀ a).toLinearMap)
        (LinearMap.range (mfderiv I₁ I j₁ b).toLinearMap))
    {K : Set M} (_hK : IsCompact K)
    {input output : HamiltonianChord P L₀ L₁} (v : ℕ → Strip P input output) {B : ℝ},
    (∀ n, (v n).energy ≤ B) → (∀ n, range (v n).map ⊆ K) →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Nonempty (RetainedProfileChain (fun n ↦ v (ψ n)))

end General

/-! ## Removal of singularities on a Hausdorff target (base context, usable for `OnePoint ℂ × M`) -/

section Removal

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F H' N : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M}

open Classical in
/-- P2, `exists_contMDiffOn_update_of_finite_area_confined` (= CompactnessPunctureLimit:809 + Δ; the limit lies
in `K`). -/
def ContMDiffOnUpdateConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ {e : M → W} (_hemb : IsEmbedding e) (_he : ContMDiff I 𝓘(ℝ, W) ∞ e) {K : Set M} (_hK : IsCompact K)
    (_hω : form.IsSymplectic) {J : SmoothAlmostComplexStructure I M} (_hJ : form.Tames J)
    {u : ℂ → M} {z₀ : ℂ} {R : ℝ} (_hR : 0 < R)
    (_hu : ContMDiffOn Iℂ I 3 u (ball z₀ R \ {z₀}))
    (_hCR : ∀ z ∈ ball z₀ R \ {z₀}, mfderiv Iℂ I u z Complex.I =
      J (u z) (mfderiv Iℂ I u z (1 : ℂ)))
    (_harea : IntegrableOn (boundaryAreaDensity form u univ) (ball z₀ R \ {z₀}))
    (_huK : MapsTo u (ball z₀ R \ {z₀}) K),
    ∃ q ∈ K, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧
      let F := Function.update u z₀ q
      ContMDiffOn Iℂ I ∞ F (ball z₀ R) ∧
        ∀ z ∈ ball z₀ R, mfderiv Iℂ I F z Complex.I = J (F z) (mfderiv Iℂ I F z (1 : ℂ))

/-- P3, `exists_smooth_lagrangian_boundary_filling_of_isClosed_confined` (= BoundaryBootstrapRemoval:201 + Δ; the
limit lies in `K`). -/
def BoundaryFillingConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ [SecondCountableTopology M] [Nonempty M]
    {e : M → W} (_he : IsSmoothEmbedding I 𝓘(ℝ, W) ∞ e) {K : Set M} (_hK : IsCompact K)
    {J : SmoothAlmostComplexStructure I M} {u : ℂ → M} {x₀ : ℂ} {R : ℝ}
    (hω : form.IsNondegenerate) (_hclosed : form.IsClosed) (_hJ : form.Tames J) {i : N → M}
    (_hL : hω.IsLagrangianEmbedding I' i) (_hC : IsClosed (range i)) (_hx₀ : x₀.im = 0) (_hR : 0 < R)
    (_hu : ContMDiffOn Iℂ I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (_hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin Iℂ I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin Iℂ I u boundaryHalfPlane z (1 : ℂ)))
    (_huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (_henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R))
    (_huK : MapsTo u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})) K),
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) ∧
      (∃ r ∈ Ioo 0 R,
        ContMDiffOn Iℂ I ∞ (Function.update u x₀ q)
          (boundaryHalfPlane ∩ ball x₀ r) ∧
        ∀ z ∈ boundaryHalfPlane ∩ ball x₀ r,
          mfderivWithin Iℂ I (Function.update u x₀ q) boundaryHalfPlane z Complex.I =
            J (Function.update u x₀ q z)
              (mfderivWithin Iℂ I (Function.update u x₀ q) boundaryHalfPlane z (1 : ℂ))) ∧
      q ∈ K

/-- P3, `exists_holomorphicDisc_of_finite_area_halfPlane_confined` (= StableExtraction2Disc:72 + Δ; the disc takes
values in `K`). -/
def HolomorphicDiscOfHalfPlaneConfinedStatement (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : Prop :=
  ∀ [SecondCountableTopology M]
    {e : M → W} (_he : IsSmoothEmbedding I 𝓘(ℝ, W) ∞ e) {K : Set M} (_hK : IsCompact K)
    {J : SmoothAlmostComplexStructure I M} {j : N → M}
    (hω : form.IsNondegenerate) (_hclosed : form.IsClosed) (_hJ : form.Tames J)
    (_hL : hω.IsLagrangianEmbedding I' j) (_hC : IsClosed (range j)) {u : ℂ → M}
    (_hu : ContMDiffOn Iℂ I ∞ u boundaryHalfPlane)
    (_hcr : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin Iℂ I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin Iℂ I u boundaryHalfPlane z (1 : ℂ)))
    (_hub : ∀ z : ℂ, z.im = 0 → u z ∈ range j)
    (_harea : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) boundaryHalfPlane)
    (_huK : MapsTo u boundaryHalfPlane K),
    ∃ d : HolomorphicDisc I (range j) J,
      (∀ z ∈ boundaryHalfPlane, d.val ((z - Complex.I) / (z + Complex.I)) = u z) ∧
      d.val.area form = ∫ z in boundaryHalfPlane, boundaryAreaDensity form u boundaryHalfPlane z ∧
      ((∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, u x ≠ u y) → d.val.Nonconstant) ∧
      MapsTo d.val (closedBall 0 1) K

end Removal

/-! ## P9 — the cylinder instantiation -/

section Cylinder

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))

local instance confinedInterfacesExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- P9, `cobordismFixedBoundary_fullAmbientInclusion_isometry`. -/
def FullAmbientInclusionIsometryStatement : Prop :=
  Isometry (cobordismFixedBoundary_fullAmbientInclusion D)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- P9, `cylindricalLocalBubble_of_datum`. -/
def CylinderLocalBubbleInstantiation : Prop :=
  ∀ (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
    {L₀ L₁ : Set (Xₘ D)} (_hRange₀ : range j₀ = L₀) (_hRange₁ : range j₁ = L₁)
    (A : StripData (nativeForm D)) (_hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (_hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁) (K : Set (Xₘ D)),
    CylindricalLocalBubble D A L₀ L₁ K

/-- P9, `cylindricalChainExtraction_of_datum`. -/
def CylinderChainExtractionInstantiation : Prop :=
  ∀ (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
    {L₀ L₁ : Set (Xₘ D)} (_hRange₀ : range j₀ = L₀) (_hRange₁ : range j₁ = L₁)
    (A : StripData (nativeForm D)) (_hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (_hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (_hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (_hC₀ : IsClosed L₀) (_hC₁ : IsClosed L₁)
    (_hFinite : Finite (HamiltonianChord A L₀ L₁))
    (_hTrans : ∀ (g : HamiltonianChord A L₀ L₁) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range) (K : Set (Xₘ D)),
    CylindricalChainExtraction D A L₀ L₁ K

end Cylinder

/-! ## `import all` access test (PLAN §1.3, §4.2 risk 1)

Each private helper of PLAN §1.3 that the later packages reuse is named once. The five sources are imported `all`
above. A private name declared in two of them does not raise an ambiguity error: it resolves to the variant of the
module imported first (here `CompactnessG3aPlanes`). Packages must therefore `import all` at most one of
`CompactnessG3aPlanes`, `HolomorphicEnergyGap`, `CompactnessG3cPunctureGradient` per file. -/

section AccessTest

open JainFirst

-- CompactnessG3aPlanes
example := @exists_eventually_uniform_chart_patches
-- CompactnessPunctureLimit 59–371 and 375–527
example := @puncture_exists_chartBall
example := @puncture_exists_norm_fderivWithin_comp_le
example := @puncture_chart_interior_energy_estimate
example := @puncture_uniform_chart_patches
example := @puncture_areaDensity_nonneg
example := @puncture_uniform_interior_estimate
example := @puncture_setIntegral_le
example := @puncture_annulus_dist_lt
example := @puncture_exists_dist_lt_mem
example := @puncture_tendsto_norm_mul_norm_fderiv
-- CompactnessG3cPunctureGradient 468–547
example := @exists_weighted_derivative_scale
-- HolomorphicDiscEnergyGap 30–165
example := @uniqueDiffOn_unitDisc
example := @contDiffAt_cayley
example := @differentiableAt_cayley
example := @mfderivWithin_complex_apply
example := @map_complex_basis
example := @map_complex_basis_mul_I
example := @mfderivWithin_comp_complex_apply
example := @areaDensity_comp_complex
example := @contMDiffOn_tangent_direction
example := @continuousOn_areaDensity
example := @cr_on_closedDisc_of_interior
example := @mfderiv_onePoint_coe_apply
-- Names shared by several sources (resolved to the first `import all` source, see above)
example := @exists_firstExit_scale
example := @areaDensity_nonneg
example := @exists_uniform_interior_estimate
example := @exists_uniform_boundary_estimate
example := @exists_uniform_chart_patches
example := @exists_chartBall
example := @exists_norm_fderivWithin_comp_le
example := @exists_chart_interior_energy_estimate

end AccessTest

end JainFirst.Unconditional.CrossBlock.Confined
