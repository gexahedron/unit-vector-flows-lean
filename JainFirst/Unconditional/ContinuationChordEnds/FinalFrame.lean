module

public import JainFirst.Unconditional.ContinuationChordEnds.ZeroHEnd
public import JainFirst.Pairwise.HamiltonianImageStripMaps
public import JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral
public import Mathlib.Topology.UniformSpace.HeineCantor
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Endpoint existence for an end with Hamiltonian on a compact target (final-time frame)

Blueprint action `continuation-maps--central-level-chord-ends`, lane `continuation_chord_ends`.

On a compact target an autonomous endpoint datum `A` with Hamiltonian is moved to its final-time frame
`chordFinalFrameData A hω` (zero Hamiltonian, Pairwise/HamiltonianImageStripData.lean) by
`w (s, t) = φ_{t → 1} (v (s, t))`. On the tail, `w` solves the final-frame equation with the moved lower
label `φ_{0 → 1} ∘ j₀` (Lagrangian by `chordFlowForward_lagrangianEmbedding`) and the same upper label,
with the same density (`chordFromFinalMap_residual_eq_zero_iff`, `chordFromFinalMap_density`, applied to
localized squares). The zero-Hamiltonian end theorem gives a limit point `p`; the complete chord of `A`
is `chordOfInitialPoint` at `φ_{1 → 0} p`, and `v (s, t) = φ_{1 → t} (w (s, t))` converges to it
uniformly by Heine–Cantor. The retained nondegeneracy `NondegeneratePair … (chordFlow A 0)` gives the
discreteness needed in the final frame (`isDiscrete_finalFrame_of_nondegeneratePair`).
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationChordEnds

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Unconditional.Extraction.SmallEnergy
  JainFirst.Unconditional.ContinuationWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {E H M Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {form : SmoothTwoForm I M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, ℝ × ℝ)

/-- **The final-frame nondegeneracy.** The retained nondegenerate pair with the actual flow gives the
identity-flow pair of the final-time frame, with the lower label moved by the time-one map. -/
theorem nondegeneratePair_finalFrame (hω : form.IsSymplectic) {A : StripData form}
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁) A hω.isNondegenerate j₀ j₁
      (chordFlow A 0)) :
    NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁) (chordFinalFrameData A hω)
      hω.isNondegenerate (chordFlow A 0 1 ∘ j₀) j₁ (fun _ x ↦ x) := by
  refine NativeInterface.V2.nondegeneratePair_zero (chordFinalFrameData A hω) hω.isNondegenerate
    (chordFlow A 0 1 ∘ j₀) j₁ (chordFlowForward_lagrangianEmbedding A hω hnd.1) hnd.2.1
    (fun _ _ ↦ rfl) ?_
  intro a b hab
  have hflow_md : MDifferentiableAt I I (chordFlow A 0 1) (j₀ a) :=
    ((chordFlow_contMDiff A hω.isNondegenerate).comp
      ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)).mdifferentiable
      (by simp) (j₀ a)
  have hlow_md : MDifferentiableAt I₀ I j₀ a :=
    hnd.1.isImmersion.contMDiff.mdifferentiable (by simp) a
  have hcomp_mf : mfderiv I₀ I (chordFlow A 0 1 ∘ j₀) a =
      (mfderiv I I (chordFlow A 0 1) (j₀ a)).comp (mfderiv I₀ I j₀ a) :=
    mfderiv_comp a hflow_md hlow_md
  have hrange : (mfderiv I₀ I (chordFlow A 0 1 ∘ j₀) a).range =
      (mfderiv I₀ I j₀ a).range.map (mfderiv I I (chordFlow A 0 1) (j₀ a)).toLinearMap := by
    rw [hcomp_mf]
    exact LinearMap.range_comp _ _
  change IsCompl (mfderiv I₀ I (chordFlow A 0 1 ∘ j₀) a).range
    ((mfderiv I₁ I j₁ b).range.map
      (tangentSpaceCast I (j₁ b) (chordFlow A 0 1 (j₀ a))).toLinearMap)
  rw [hrange]
  exact hnd.2.2.2 a b hab

/-- **Isolated final-frame endpoints from the retained nondegenerate operators.** -/
theorem isDiscrete_finalFrame_of_nondegeneratePair (hω : form.IsSymplectic) {A : StripData form}
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁) A hω.isNondegenerate j₀ j₁
      (chordFlow A 0)) :
    IsDiscrete (range (chordFlow A 0 1 ∘ j₀) ∩ range j₁) :=
  isDiscrete_of_nondegeneratePair_id hω.isNondegenerate (nondegeneratePair_finalFrame hω hnd)

/-- The final-frame reading of a raw closed-strip map. -/
def finalFrameRaw (A : StripData form) (v : R2 → M) (z : R2) : M :=
  chordFlow A z.2 1 (v z)

theorem finalFrameRaw_smooth (A : StripData form) (hω : form.IsNondegenerate) {v : R2 → M}
    (hv : ContMDiffOn IR I ∞ v closedStrip) :
    ContMDiffOn IR I ∞ (finalFrameRaw A v) closedStrip := by
  have h₁ : ContMDiff IR (𝓘(ℝ).prod 𝓘(ℝ)) ∞ (fun z : ℝ × ℝ ↦ (z.2, (1 : ℝ))) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_snd.prodMk contDiff_const).contMDiff
  exact (chordFlow_contMDiff A hω).comp_contMDiffOn (h₁.contMDiffOn.prodMk hv)

theorem chordFlow_finalFrameRaw (A : StripData form) (hω : form.IsNondegenerate) (v : R2 → M)
    (z : R2) : chordFlow A 1 z.2 (finalFrameRaw A v z) = v z := by
  rw [finalFrameRaw, chordFlow_trans A hω, chordFlow_self]

/-- Near an interior point, the square obtained by flowing back the localized square of the
final-frame reading is the original map. -/
private theorem fromFinal_localSquare_eventuallyEq (A : StripData form) (hω : form.IsNondegenerate)
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip) {z : R2} (hz : z ∈ openStrip) :
    stripMap (chordFromFinalMap A hω
      (localSquare (finalFrameRaw_smooth A hω hv).continuousOn z.1)) =ᶠ[𝓝 z] v := by
  have hopen : IsOpen (openStrip ∩ {y : ℝ × ℝ | |y.1 - z.1| < 1}) :=
    (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hz, by simp⟩] with y hy
  have hyS : y ∈ closedStrip := Ioo_subset_Icc_self hy.1
  rw [stripMap_chordFromFinalMap A hω _ hyS,
    stripMap_localSquare_of_near (finalFrameRaw_smooth A hω hv).continuousOn hyS hy.2.le,
    chordFlow_finalFrameRaw A hω]

/-- The final-frame reading solves the final-frame equation wherever the original map solves the
endpoint equation. -/
theorem finalFrame_equation (A : StripData form) (hω : form.IsSymplectic) {v : R2 → M}
    (hv : ContMDiffOn IR I ∞ v closedStrip) {z : R2} (hz : z ∈ openStrip)
    (h : StripEquationAt A v z) :
    StripEquationAt (chordFinalFrameData A hω) (finalFrameRaw A v) z := by
  let hw := finalFrameRaw_smooth A hω.isNondegenerate hv
  let m' := localSquare hw.continuousOn z.1
  have h1 : StripEquationAt A (stripMap (chordFromFinalMap A hω.isNondegenerate m')) z :=
    (stripEquationAt_congr (fromFinal_localSquare_eventuallyEq A hω.isNondegenerate hv hz)).2 h
  have h2 := (residual_eq_zero_iff_intrinsic A _ z).2 h1
  have h3 := (chordFromFinalMap_residual_eq_zero_iff A hω m' (localSquare_smooth hw z.1) hz).1 h2
  have h4 := (residual_eq_zero_iff_intrinsic (chordFinalFrameData A hω) m' z).1 h3
  exact (stripEquationAt_congr
    (stripMap_localSquare_eventuallyEq hw.continuousOn hz (by simp))).1 h4

/-- The final-frame density is the original endpoint density. -/
theorem finalFrame_density (A : StripData form) (hω : form.IsSymplectic) {v : R2 → M}
    (hv : ContMDiffOn IR I ∞ v closedStrip) {z : R2} (hz : z ∈ openStrip) :
    stripRawDensity (chordFinalFrameData A hω) (finalFrameRaw A v) z = stripRawDensity A v z := by
  let hw := finalFrameRaw_smooth A hω.isNondegenerate hv
  let m' := localSquare hw.continuousOn z.1
  rw [← stripRawDensity_congr (A := A)
      (fromFinal_localSquare_eventuallyEq A hω.isNondegenerate hv hz),
    ← stripDensity_eq_stripRawDensity, chordFromFinalMap_density A hω m' (localSquare_smooth hw z.1) hz,
    stripDensity_eq_stripRawDensity]
  exact (stripRawDensity_congr (stripMap_localSquare_eventuallyEq hw.continuousOn hz (by simp))).symm

/-- From a uniform final-frame limit point to the complete chord of `A` and the uniform convergence of
the original map to it. -/
theorem exists_chord_of_finalFrame_tendsto (A : StripData form) (hω : form.IsNondegenerate)
    {j₀ : N₀ → M} {j₁ : N₁ → M} {v : R2 → M} {l : Filter ℝ} {p : M}
    (hp : p ∈ range (chordFlow A 0 1 ∘ j₀) ∩ range j₁)
    (hconv : TendstoUniformlyOn (fun s t ↦ finalFrameRaw A v (s, t)) (fun _ ↦ p) l
      (Icc (0 : ℝ) 1)) :
    ∃ x : HamiltonianChord A (range j₀) (range j₁),
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ x.val (chordParameter t)) l
        (Icc (0 : ℝ) 1) := by
  obtain ⟨⟨a, ha⟩, hp₁⟩ := hp
  let q := chordFlow A 1 0 p
  have hq₀ : q = j₀ a := by
    simp only [q, ← ha, comp_apply, chordFlow_trans A hω, chordFlow_self]
  have hq₁ : chordFlow A 0 1 q = p := by
    simp only [q, chordFlow_trans A hω, chordFlow_self]
  have hq : q ∈ chordInitialPoints A (range j₀) (range j₁) := by
    change q ∈ range j₀ ∩ chordFlow A 0 1 ⁻¹' range j₁
    exact ⟨⟨a, hq₀.symm⟩, show chordFlow A 0 1 q ∈ range j₁ by rw [hq₁]; exact hp₁⟩
  let x := chordOfInitialPoint A hω ⟨q, hq⟩
  have hx0 : x.val chordStart = q := by
    simp [x, chordOfInitialPoint]
  have hxval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x.val (chordParameter t) = chordFlow A 1 t p := by
    have hct : ((chordParameter t : ChordInterval) : ℝ) = t :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
    rw [← chord_eq_flow A hω x (chordParameter t), hx0, hct]
    simp only [q, chordFlow_trans A hω]
  refine ⟨x, ?_⟩
  have hF : Continuous (fun r : ℝ × M ↦ chordFlow A 1 r.1 r.2) :=
    ((chordFlow_contMDiff A hω).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)).continuous
  have hUC := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ : IsCompact (univ : Set M))).uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hUC
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := hUC ε hε
  filter_upwards [hconv δ hδ] with s hs t ht
  have h1 := hmod (t, p) ⟨ht, mem_univ _⟩ (t, finalFrameRaw A v (s, t)) ⟨ht, mem_univ _⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hs t ht)
  rw [hxval t ht, ← chordFlow_finalFrameRaw A hω v (s, t)]
  exact h1

private theorem finalFrame_lower_closed (hω : form.IsSymplectic) (A : StripData form)
    {j₀ : N₀ → M} (hclosed₀ : IsClosed (range j₀)) : IsClosed (range (chordFlow A 0 1 ∘ j₀)) := by
  rw [range_comp]
  exact (hclosed₀.isCompact.image ((chordFlow_contMDiff A hω.isNondegenerate).comp
    ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)).continuous).isClosed

private theorem finalFrame_integrable (hω : form.IsSymplectic) (A : StripData form) {v : R2 → M}
    (hv : ContMDiffOn IR I ∞ v closedStrip) {W : Set R2} (hWm : MeasurableSet W)
    (hWS : W ⊆ closedStrip) (hInt : IntegrableOn (stripRawDensity A v) W) :
    IntegrableOn (stripRawDensity (chordFinalFrameData A hω) (finalFrameRaw A v)) W := by
  refine hInt.congr_fun_ae ?_
  rw [EventuallyEq, ae_restrict_iff' hWm]
  filter_upwards [closedStrip_ae_le_openStrip hWS] with z hz hzW
  exact (finalFrame_density A hω hv (hz hzW)).symm

/-- **Endpoint existence at `+∞` on a compact target, with Hamiltonian.** A smooth closed-strip map
solving the endpoint equation of `A` with its two closed labels on `[R, ∞) × [0, 1]`, with integrable
density there, converges uniformly at `+∞` to a complete Hamiltonian chord of `A` between the two
labels. The retained nondegeneracy of `A` (with its actual flow) is the only input on the end. -/
theorem exists_chord_tendsto_atTop_of_compact (hω : form.IsSymplectic)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι)
    {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁) A hω.isNondegenerate j₀ j₁
      (chordFlow A 0))
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip) {R : ℝ}
    (hEq : ∀ z ∈ openStrip, R ≤ z.1 → StripEquationAt A v z)
    (hL₀ : ∀ z ∈ closedStrip, R ≤ z.1 → z.2 = 0 → v z ∈ range j₀)
    (hL₁ : ∀ z ∈ closedStrip, R ≤ z.1 → z.2 = 1 → v z ∈ range j₁)
    (hInt : IntegrableOn (stripRawDensity A v) (Ici R ×ˢ Icc (0 : ℝ) 1)) :
    ∃ x : HamiltonianChord A (range j₀) (range j₁),
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ x.val (chordParameter t)) atTop
        (Icc (0 : ℝ) 1) := by
  have hw := finalFrameRaw_smooth A hω.isNondegenerate hv
  obtain ⟨p, hp, hconv⟩ := exists_tendsto_atTop_of_zeroH hω.isNondegenerate hι hιe
    (A := chordFinalFrameData A hω) (fun _ _ ↦ rfl)
    (chordFlowForward_lagrangianEmbedding A hω hnd.1) hnd.2.1
    (finalFrame_lower_closed hω A hclosed₀) hclosed₁
    (isDiscrete_finalFrame_of_nondegeneratePair hω hnd) isCompact_univ hw (mapsTo_univ _ _)
    (fun z hz hzR ↦ finalFrame_equation A hω hv hz (hEq z hz hzR))
    (fun z hz hzR h0 ↦ by
      obtain ⟨a, ha⟩ := hL₀ z hz hzR h0
      exact ⟨a, by simp only [comp_apply, finalFrameRaw, h0, ha]⟩)
    (fun z hz hzR h1 ↦ by
      simp only [finalFrameRaw, h1, chordFlow_self]
      exact hL₁ z hz hzR h1)
    (finalFrame_integrable hω A hv (measurableSet_Ici.prod measurableSet_Icc) (fun z hz ↦ hz.2)
      hInt)
  exact exists_chord_of_finalFrame_tendsto A hω.isNondegenerate hp hconv

/-- **Endpoint existence at `-∞` on a compact target, with Hamiltonian.** -/
theorem exists_chord_tendsto_atBot_of_compact (hω : form.IsSymplectic)
    {ι : M → Y} (hι : ContMDiff I 𝓘(ℝ, Y) ∞ ι) (hιe : IsEmbedding ι)
    {A : StripData form} {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁) A hω.isNondegenerate j₀ j₁
      (chordFlow A 0))
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {v : R2 → M} (hv : ContMDiffOn IR I ∞ v closedStrip) {R : ℝ}
    (hEq : ∀ z ∈ openStrip, z.1 ≤ -R → StripEquationAt A v z)
    (hL₀ : ∀ z ∈ closedStrip, z.1 ≤ -R → z.2 = 0 → v z ∈ range j₀)
    (hL₁ : ∀ z ∈ closedStrip, z.1 ≤ -R → z.2 = 1 → v z ∈ range j₁)
    (hInt : IntegrableOn (stripRawDensity A v) (Iic (-R) ×ˢ Icc (0 : ℝ) 1)) :
    ∃ x : HamiltonianChord A (range j₀) (range j₁),
      TendstoUniformlyOn (fun s t ↦ v (s, t)) (fun t ↦ x.val (chordParameter t)) atBot
        (Icc (0 : ℝ) 1) := by
  have hw := finalFrameRaw_smooth A hω.isNondegenerate hv
  obtain ⟨p, hp, hconv⟩ := exists_tendsto_atBot_of_zeroH hω.isNondegenerate hι hιe
    (A := chordFinalFrameData A hω) (fun _ _ ↦ rfl)
    (chordFlowForward_lagrangianEmbedding A hω hnd.1) hnd.2.1
    (finalFrame_lower_closed hω A hclosed₀) hclosed₁
    (isDiscrete_finalFrame_of_nondegeneratePair hω hnd) isCompact_univ hw (mapsTo_univ _ _)
    (fun z hz hzR ↦ finalFrame_equation A hω hv hz (hEq z hz hzR))
    (fun z hz hzR h0 ↦ by
      obtain ⟨a, ha⟩ := hL₀ z hz hzR h0
      exact ⟨a, by simp only [comp_apply, finalFrameRaw, h0, ha]⟩)
    (fun z hz hzR h1 ↦ by
      simp only [finalFrameRaw, h1, chordFlow_self]
      exact hL₁ z hz hzR h1)
    (finalFrame_integrable hω A hv (measurableSet_Iic.prod measurableSet_Icc) (fun z hz ↦ hz.2)
      hInt)
  exact exists_chord_of_finalFrame_tendsto A hω.isNondegenerate hp hconv

end JainFirst.Unconditional.ContinuationChordEnds
