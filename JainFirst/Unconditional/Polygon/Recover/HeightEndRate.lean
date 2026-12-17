module

public import JainFirst.Floer.V4.PolygonCharts.HalfStripReflectionC1
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
public import JainFirst.StripGluingTailChartBounds
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary

/-!
# One spectral-gap rate for the half-strip ends of every height chord (Gate 2, recovery R2)

Source: Robbin–Salamon, *Asymptotic behaviour of holomorphic strips* (2001), Theorems A–B: a
finite-energy holomorphic half-strip with Lagrangian boundary converging to a nondegenerate chord
decays, with its first derivatives, at every rate below the spectral gap of the asymptotic
operator; Seidel, *Fukaya categories and Picard–Lefschetz theory*, §8h–i (weights below the gap).
The project's half-strip form of that theorem is
`Native.Slice.Block.exists_common_halfStripC1_chart_atTop` / `…_atBot` (Darboux chart at the corner,
`IsStripSpectralGap`, the longitudinal cap of `HalfStripCap.lean`): there the rate `γ` is chosen
from the CORNER data alone, before the half-strip map.

This module keeps that order of quantifiers, so that the rate is a property of the chord and can be
compared with the selected weight:

* `exists_chord_halfStripRate_atTop`, `exists_chord_halfStripRate_atBot` (generic): for one chord,
  one `γ > 0` such that EVERY half-strip map with the corner hypotheses (smooth, eventually
  `J`-holomorphic, boundary on the two Lagrangians, converging to the chord start, finite area)
  satisfies the `C¹` bound `C e^{-κ|s|}` for every `κ < γ`, in EVERY chart centred at the chord start.
* `HeightHalfStripRate G φ γ`: this statement at the rate `γ` for every height chord of every
  label pair and both end signs (straightened coordinates of `roundGraphHeightPairData`, `J₀`).
* `exists_heightHalfStripRate`: one `γ > 0` for all of them (finite minimum over the finitely many
  chords; the gap depends only on the height Hamiltonian, the branes and `J₀` at the chord).
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Recover

open JainFirst.Floer JainFirst.Floer.V4

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

/-- A positive minimum below finitely many positive numbers. -/
theorem exists_pos_le_of_finite {Q : Type} [Finite Q] (α : Q → ℝ) (hα : ∀ q, 0 < α q) :
    ∃ γ > (0 : ℝ), ∀ q, γ ≤ α q := by
  classical
  have := Fintype.ofFinite Q
  by_cases h : (Finset.univ : Finset Q).Nonempty
  · exact ⟨Finset.univ.inf' h α, (Finset.lt_inf'_iff h).2 fun q _ ↦ hα q,
      fun q ↦ Finset.inf'_le α (Finset.mem_univ q)⟩
  · exact ⟨1, one_pos, fun q ↦ (h ⟨q, Finset.mem_univ q⟩).elim⟩

section Generic

variable {E H M F₀ H₀ N₀ F₁ H₁ N₁ W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} (B : StripData form) (hform : form.IsSymplectic)
  {J : SmoothAlmostComplexStructure I M} (hcomp : form.Compatible J)
  {i₀ : N₀ → M} {i₁ : N₁ → M}
  (hnd : NativeInterface.V2.NondegeneratePair (I₀ := I₀) (I₁ := I₁)
    B hform.isNondegenerate i₀ i₁ (chordFlow B 0))
  (g : HamiltonianChord B (range i₀) (range i₁))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [CompactSpace M] in
/-- Differentiability within the closed strip on the interior of a smooth half-strip domain. -/
theorem mdifferentiableWithinAt_of_contMDiffOn_prod {v : ℝ × ℝ → M} {K : Set ℝ}
    (hv : ContMDiffOn P I ∞ v (K ×ˢ T)) {s t : ℝ} (hs : K ∈ 𝓝 s) (ht : t ∈ T) :
    MDifferentiableWithinAt P I v S (s, t) := by
  obtain ⟨O, hOK, hO, hsO⟩ := mem_nhds_iff.1 hs
  have hmem : K ×ˢ T ∈ 𝓝[S] (s, t) := by
    refine mem_nhdsWithin.2 ⟨O ×ˢ univ, hO.prod isOpen_univ, ⟨hsO, mem_univ _⟩, ?_⟩
    rintro ⟨q₁, q₂⟩ ⟨⟨h₁, -⟩, -, h₂⟩
    exact ⟨hOK h₁, h₂⟩
  exact ((hv (s, t) ⟨mem_of_mem_nhds hs, ht⟩).mono_of_mem_nhdsWithin hmem).mdifferentiableWithinAt
    (by simp)

include hform hcomp hnd in
/-- **One rate for every positive half-strip at a chord.** The rate `γ` is chosen from the chord
alone (Robbin–Salamon, Theorems A–B, in the form `exists_common_halfStripC1_chart_atTop`); every
half-strip map with the corner hypotheses decays at every `κ < γ`, in every chart centred at the
chord start. -/
theorem exists_chord_halfStripRate_atTop :
    ∃ γ > (0 : ℝ), ∀ (a : ℝ) (v : ℝ × ℝ → M), ContMDiffOn P I ∞ v (Ici a ×ˢ T) →
      (∀ᶠ s : ℝ in atTop, ∀ t ∈ T, mfderivWithin P I v S (s, t) (0, 1) =
        J (v (s, t)) (mfderivWithin P I v S (s, t) (1, 0))) →
      (∀ s ≥ a, v (s, 0) ∈ range i₀) → (∀ s ≥ a, chordFlow B 0 1 (v (s, 1)) ∈ range i₁) →
      Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 (g.val chordStart)) →
      IntegrableOn (stripSymplecticAreaDensity form v) (Ici a ×ˢ T) →
      ∀ ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞, g.val chordStart ∈ ψ.source →
        ψ (g.val chordStart) = 0 → ∀ κ : ℝ, 0 < κ → κ < γ → ∃ C > (0 : ℝ),
          ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, v (s, t) ∈ ψ.source ∧
            ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
  let j := chordFlow B 1 0 ∘ i₁
  obtain ⟨p, hp⟩ := g.property.1
  obtain ⟨q, hq⟩ := g.property.2.1
  have hpq : chordFlow B 0 1 (i₀ p) = i₁ q := by
    rw [hp, hq]
    exact chord_eq_flow B hform.isNondegenerate g chordFinish
  have hcorner : i₀ p = j q := by
    change i₀ p = chordFlow B 1 0 (i₁ q)
    rw [← hpq, chordFlow_trans B hform.isNondegenerate, chordFlow_self]
  obtain ⟨χ, _, hx, hzero, _, _, _, _, _, γ, hγ, _, hdec⟩ :=
    Native.Slice.Block.exists_common_halfStripC1_chart_atTop hform hcomp hnd.1
      (chordFlowReverse_lagrangianEmbedding B hform hnd.2.1 1) hcorner
      (chordFlowReverse_tangent_isCompl B hform hnd p q hpq)
  refine ⟨γ, hγ, fun a v hv hcr hl hu hlim harea ψ hψ hψ₀ κ hκ hκγ ↦ ?_⟩
  have hu' : ∀ s ≥ a, v (s, 1) ∈ range j := by
    intro s hs
    obtain ⟨c, hc⟩ := hu s hs
    refine ⟨c, ?_⟩
    change chordFlow B 1 0 (i₁ c) = v (s, 1)
    rw [hc, chordFlow_trans B hform.isNondegenerate, chordFlow_self]
  have hlim' : Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 (i₀ p)) := by
    rw [hp]
    exact hlim
  obtain ⟨C, hC, hb⟩ := hdec a v hv hcr hl hu' hlim' harea κ hκ hκγ
  have hd : ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, MDifferentiableWithinAt P I v S (s, t) := by
    filter_upwards [eventually_gt_atTop a] with s hs t ht
    exact mdifferentiableWithinAt_of_contMDiffOn_prod hv (Ici_mem_nhds hs) ht
  obtain ⟨C', hC', hB⟩ :=
    StripGluing.exists_exp_end_bound_changeChart_of_eventually_mdifferentiableWithinAt
      χ ψ (hp ▸ hx) hψ (hp ▸ hzero) hψ₀ hd hlim hC (fun s ↦ -κ * s)
      (hb.mono fun _ hs t ht ↦ (hs t ht).2)
  refine ⟨C', hC', ?_⟩
  filter_upwards [hB, eventually_ge_atTop (0 : ℝ)] with s hs hs₀ t ht
  rw [abs_of_nonneg hs₀]
  exact hs t ht

include hform hcomp hnd in
/-- **One rate for every negative half-strip at a chord** (reflection of the positive case,
`exists_common_halfStripC1_chart_atBot`). -/
theorem exists_chord_halfStripRate_atBot :
    ∃ γ > (0 : ℝ), ∀ (a : ℝ) (v : ℝ × ℝ → M), ContMDiffOn P I ∞ v (Iic (-a) ×ˢ T) →
      (∀ᶠ s : ℝ in atBot, ∀ t ∈ T, mfderivWithin P I v S (s, t) (0, 1) =
        J (v (s, t)) (mfderivWithin P I v S (s, t) (1, 0))) →
      (∀ s ≤ -a, v (s, 0) ∈ range i₀) → (∀ s ≤ -a, chordFlow B 0 1 (v (s, 1)) ∈ range i₁) →
      Tendsto v (atBot ×ˢ 𝓟 T) (𝓝 (g.val chordStart)) →
      IntegrableOn (stripSymplecticAreaDensity form v) (Iic (-a) ×ˢ T) →
      ∀ ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞, g.val chordStart ∈ ψ.source →
        ψ (g.val chordStart) = 0 → ∀ κ : ℝ, 0 < κ → κ < γ → ∃ C > (0 : ℝ),
          ∀ᶠ s : ℝ in atBot, ∀ t ∈ T, v (s, t) ∈ ψ.source ∧
            ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
  let j := chordFlow B 1 0 ∘ i₁
  obtain ⟨p, hp⟩ := g.property.1
  obtain ⟨q, hq⟩ := g.property.2.1
  have hpq : chordFlow B 0 1 (i₀ p) = i₁ q := by
    rw [hp, hq]
    exact chord_eq_flow B hform.isNondegenerate g chordFinish
  have hcorner : i₀ p = j q := by
    change i₀ p = chordFlow B 1 0 (i₁ q)
    rw [← hpq, chordFlow_trans B hform.isNondegenerate, chordFlow_self]
  have hcenter : j q = g.val chordStart := hcorner.symm.trans hp
  obtain ⟨χ, _, hx, hzero, _, _, _, _, _, γ, hγ, _, hdec⟩ :=
    Native.Slice.Block.exists_common_halfStripC1_chart_atBot hform hcomp hnd.1
      (chordFlowReverse_lagrangianEmbedding B hform hnd.2.1 1) hcorner
      (chordFlowReverse_tangent_isCompl B hform hnd p q hpq)
  refine ⟨γ, hγ, fun a v hv hcr hl hu hlim harea ψ hψ hψ₀ κ hκ hκγ ↦ ?_⟩
  have hu' : ∀ s ≤ -a, v (s, 1) ∈ range j := by
    intro s hs
    obtain ⟨c, hc⟩ := hu s hs
    refine ⟨c, ?_⟩
    change chordFlow B 1 0 (i₁ c) = v (s, 1)
    rw [hc, chordFlow_trans B hform.isNondegenerate, chordFlow_self]
  have hlim' : Tendsto v (atBot ×ˢ 𝓟 T) (𝓝 (j q)) := by
    rw [hcenter]
    exact hlim
  obtain ⟨C, hC, hb⟩ := hdec a v hv hcr hl hu' hlim' harea κ hκ hκγ
  have hd : ∀ᶠ s : ℝ in atBot, ∀ t ∈ T, MDifferentiableWithinAt P I v S (s, t) := by
    filter_upwards [eventually_lt_atBot (-a)] with s hs t ht
    exact mdifferentiableWithinAt_of_contMDiffOn_prod hv (Iic_mem_nhds hs) ht
  obtain ⟨C', hC', hB⟩ :=
    StripGluing.exists_exp_end_bound_changeChart_of_eventually_mdifferentiableWithinAt
      χ ψ (hcenter ▸ hx) hψ (hcenter ▸ hzero) hψ₀ hd hlim hC (fun s ↦ κ * s)
      (hb.mono fun _ hs t ht ↦ (hs t ht).2)
  refine ⟨C', hC', ?_⟩
  filter_upwards [hB, eventually_le_atBot (0 : ℝ)] with s hs hs₀ t ht
  rw [abs_of_nonpos hs₀, neg_mul_neg]
  exact hs t ht

end Generic

/-! ### The height chords -/

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "J₀" => potentialProductStructure (Dart E)
local notation "Label" => Option V2.Label
local notation "L" X => V2.decoratedLabels G X
local notation "j" X => decoratedBraneParam G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

/-- **The half-strip rate property at the rate `γ`** for every height chord `g` of every label
pair, at input ends (`atTop`, first conjunct) and output ends (`atBot`, second conjunct), in the
chord-flow straightened coordinates of the height Hamiltonian: every smooth half-strip map that is
eventually `J₀`-holomorphic, has its lower side on `L X` and its (flowed) upper side on `L Y`,
converges to the chord start and has finite area, satisfies the `C¹` bound `C e^{-κ|s|}` for every
`κ < γ`, in every chart centred at the chord start. -/
@[expose] def HeightHalfStripRate (γ : ℝ) : Prop :=
  (∀ (X Y : Label) (g : HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y)) (a : ℝ)
      (v : ℝ × ℝ → Mₛ), ContMDiffOn P Iₛ ∞ v (Ici a ×ˢ T) →
      (∀ᶠ s : ℝ in atTop, ∀ t ∈ T, mfderivWithin P Iₛ v S (s, t) (0, 1) =
        (J₀) (v (s, t)) (mfderivWithin P Iₛ v S (s, t) (1, 0))) →
      (∀ s ≥ a, v (s, 0) ∈ (L X)) → (∀ s ≥ a, chordFlow (pair₀ X Y) 0 1 (v (s, 1)) ∈ (L Y)) →
      Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 (g.val chordStart)) →
      IntegrableOn (stripSymplecticAreaDensity (sphereProductForm (Dart E)) v) (Ici a ×ˢ T) →
      ∀ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Mₛ Fibre ∞, g.val chordStart ∈ ψ.source →
        ψ (g.val chordStart) = 0 → ∀ κ : ℝ, 0 < κ → κ < γ → ∃ C > (0 : ℝ),
          ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, v (s, t) ∈ ψ.source ∧
            ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C * Real.exp (-κ * |s|)) ∧
  (∀ (X Y : Label) (g : HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y)) (a : ℝ)
      (v : ℝ × ℝ → Mₛ), ContMDiffOn P Iₛ ∞ v (Iic (-a) ×ˢ T) →
      (∀ᶠ s : ℝ in atBot, ∀ t ∈ T, mfderivWithin P Iₛ v S (s, t) (0, 1) =
        (J₀) (v (s, t)) (mfderivWithin P Iₛ v S (s, t) (1, 0))) →
      (∀ s ≤ -a, v (s, 0) ∈ (L X)) → (∀ s ≤ -a, chordFlow (pair₀ X Y) 0 1 (v (s, 1)) ∈ (L Y)) →
      Tendsto v (atBot ×ˢ 𝓟 T) (𝓝 (g.val chordStart)) →
      IntegrableOn (stripSymplecticAreaDensity (sphereProductForm (Dart E)) v) (Iic (-a) ×ˢ T) →
      ∀ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Mₛ Fibre ∞, g.val chordStart ∈ ψ.source →
        ψ (g.val chordStart) = 0 → ∀ κ : ℝ, 0 < κ → κ < γ → ∃ C > (0 : ℝ),
          ∀ᶠ s : ℝ in atBot, ∀ t ∈ T, v (s, t) ∈ ψ.source ∧
            ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C * Real.exp (-κ * |s|))

/-- The rate property is inherited by every smaller positive rate. -/
theorem HeightHalfStripRate.mono {γ γ' : ℝ} (h : HeightHalfStripRate G φ γ) (hle : γ' ≤ γ) :
    HeightHalfStripRate G φ γ' :=
  ⟨fun X Y g a v hv hcr hl hu hlim harea ψ hψ hψ₀ κ hκ hκγ ↦
      h.1 X Y g a v hv hcr hl hu hlim harea ψ hψ hψ₀ κ hκ (hκγ.trans_le hle),
    fun X Y g a v hv hcr hl hu hlim harea ψ hψ hψ₀ κ hκ hκγ ↦
      h.2 X Y g a v hv hcr hl hu hlim harea ψ hψ hψ₀ κ hκ (hκγ.trans_le hle)⟩

/-- **One spectral-gap rate for all height chords.** -/
theorem exists_heightHalfStripRate : ∃ γ > (0 : ℝ), HeightHalfStripRate G φ γ := by
  classical
  have hcomp := Native.Slice.Block.productStructure_compatible (Dart E)
  have htop : ∀ (X Y : Label) (g : HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y)),
      ∃ γ > (0 : ℝ), ∀ (a : ℝ) (v : ℝ × ℝ → Mₛ), ContMDiffOn P Iₛ ∞ v (Ici a ×ˢ T) →
      (∀ᶠ s : ℝ in atTop, ∀ t ∈ T, mfderivWithin P Iₛ v S (s, t) (0, 1) =
        (J₀) (v (s, t)) (mfderivWithin P Iₛ v S (s, t) (1, 0))) →
      (∀ s ≥ a, v (s, 0) ∈ (L X)) → (∀ s ≥ a, chordFlow (pair₀ X Y) 0 1 (v (s, 1)) ∈ (L Y)) →
      Tendsto v (atTop ×ˢ 𝓟 T) (𝓝 (g.val chordStart)) →
      IntegrableOn (stripSymplecticAreaDensity (sphereProductForm (Dart E)) v) (Ici a ×ˢ T) →
      ∀ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Mₛ Fibre ∞, g.val chordStart ∈ ψ.source →
        ψ (g.val chordStart) = 0 → ∀ κ : ℝ, 0 < κ → κ < γ → ∃ C > (0 : ℝ),
          ∀ᶠ s : ℝ in atTop, ∀ t ∈ T, v (s, t) ∈ ψ.source ∧
            ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
    intro X Y
    have hnd := (decorated_nativeNondegenerate_iff G φ (pair₀ X Y) (V2.decoration X)
      (V2.decoration Y)).1 (roundGraphRelativePair_nativeNondegenerate G φ pair₀ (fun _ _ ↦ rfl) X Y)
    have hc := exists_chord_halfStripRate_atTop (W := Fibre) (i₀ := j X) (i₁ := j Y) (pair₀ X Y)
      hσ hcomp hnd
    rw [range_decoratedBraneParam G φ (V2.decoration X),
      range_decoratedBraneParam G φ (V2.decoration Y)] at hc
    exact hc
  have hbot : ∀ (X Y : Label) (g : HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y)),
      ∃ γ > (0 : ℝ), ∀ (a : ℝ) (v : ℝ × ℝ → Mₛ), ContMDiffOn P Iₛ ∞ v (Iic (-a) ×ˢ T) →
      (∀ᶠ s : ℝ in atBot, ∀ t ∈ T, mfderivWithin P Iₛ v S (s, t) (0, 1) =
        (J₀) (v (s, t)) (mfderivWithin P Iₛ v S (s, t) (1, 0))) →
      (∀ s ≤ -a, v (s, 0) ∈ (L X)) → (∀ s ≤ -a, chordFlow (pair₀ X Y) 0 1 (v (s, 1)) ∈ (L Y)) →
      Tendsto v (atBot ×ˢ 𝓟 T) (𝓝 (g.val chordStart)) →
      IntegrableOn (stripSymplecticAreaDensity (sphereProductForm (Dart E)) v) (Iic (-a) ×ˢ T) →
      ∀ ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Mₛ Fibre ∞, g.val chordStart ∈ ψ.source →
        ψ (g.val chordStart) = 0 → ∀ κ : ℝ, 0 < κ → κ < γ → ∃ C > (0 : ℝ),
          ∀ᶠ s : ℝ in atBot, ∀ t ∈ T, v (s, t) ∈ ψ.source ∧
            ‖ψ (v (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ v) S (s, t)‖ ≤ C * Real.exp (-κ * |s|) := by
    intro X Y
    have hnd := (decorated_nativeNondegenerate_iff G φ (pair₀ X Y) (V2.decoration X)
      (V2.decoration Y)).1 (roundGraphRelativePair_nativeNondegenerate G φ pair₀ (fun _ _ ↦ rfl) X Y)
    have hc := exists_chord_halfStripRate_atBot (W := Fibre) (i₀ := j X) (i₁ := j Y) (pair₀ X Y)
      hσ hcomp hnd
    rw [range_decoratedBraneParam G φ (V2.decoration X),
      range_decoratedBraneParam G φ (V2.decoration Y)] at hc
    exact hc
  choose γt hγt ht using htop
  choose γb hγb hb using hbot
  have : ∀ X Y : Label, Finite (HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y)) :=
    fun X Y ↦ @Finite.of_fintype _ (roundGraphHeightPairGenerators G φ X Y)
  let Q := Σ X : Label, Σ Y : Label, HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y)
  obtain ⟨γ₁, hγ₁, hle₁⟩ := exists_pos_le_of_finite (Q := Q) (fun q ↦ γt q.1 q.2.1 q.2.2)
    (fun q ↦ hγt q.1 q.2.1 q.2.2)
  obtain ⟨γ₂, hγ₂, hle₂⟩ := exists_pos_le_of_finite (Q := Q) (fun q ↦ γb q.1 q.2.1 q.2.2)
    (fun q ↦ hγb q.1 q.2.1 q.2.2)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_, ?_⟩
  · intro X Y g a v hv hcr hl hu hlim harea ψ hψ hψ₀ κ hκ hκγ
    exact ht X Y g a v hv hcr hl hu hlim harea ψ hψ hψ₀ κ hκ
      ((hκγ.trans_le (min_le_left _ _)).trans_le (hle₁ ⟨X, Y, g⟩))
  · intro X Y g a v hv hcr hl hu hlim harea ψ hψ hψ₀ κ hκ hκγ
    exact hb X Y g a v hv hcr hl hu hlim harea ψ hψ hψ₀ κ hκ
      ((hκγ.trans_le (min_le_right _ _)).trans_le (hle₂ ⟨X, Y, g⟩))

end JainFirst.Unconditional.Polygon.Recover
