module

public import JainFirst.StripRelativeClassSmooth
public import JainFirst.StripEnergyClass
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The relative class of a compactified strip

A strip with boundary on two labels whose ends converge to points extends continuously to the
compactified strip `EReal × [0, 1]` (`exists_continuous_stripCompactification`). Reparametrizing
the infinite coordinate by a monotone surjection of the unit interval onto `EReal` gives a
labelled square with constant vertical edges, and its class is the relative class `[u]` of the
strip in `PolygonClass`.

A smooth capped exhaustion of the strip is a sequence of labelled squares that are restrictions of
maps of the plane smooth near the unit square, with smooth bottom and top edge curves in the
labels, each homotopic to the compactified strip through labelled squares. The class of each of
them is `[u]` by homotopy invariance (`LabelledSquare.polygonClass_eq_of_homotopy`), and its
area is the integral of its area density over the unit square
(`integrationIntCochain_squareSmoothChain`). This discharges the representation hypothesis of
`stripMetricEnergy_toReal_eq_polygonArea_of_exhaustion`, and reduces its cap hypothesis to the
convergence of these square integrals to the strip-window integrals.
-/

public noncomputable section

open CategoryTheory Filter MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

section EndParameter

/-- The infinite coordinate of the compactified strip as a function of the unit interval:
`s ↦ log (s / (1 - s))` in the interior, with the two endpoints sent to `⊥` and `⊤`. -/
def stripEndParamFun (s : unitInterval) : EReal :=
  if (s : ℝ) = 0 then ⊥ else if (s : ℝ) = 1 then ⊤ else
    ((Real.log ((s : ℝ) / (1 - s)) : ℝ) : EReal)

private theorem stripEndParamFun_monotone : Monotone stripEndParamFun := by
  intro s s' hss'
  have hle : (s : ℝ) ≤ s' := hss'
  unfold stripEndParamFun
  by_cases h0 : (s : ℝ) = 0
  · simp [h0]
  by_cases h1' : (s' : ℝ) = 1
  · simp [h1']
  have h0' : (s' : ℝ) ≠ 0 := fun h ↦ h0 (le_antisymm (h ▸ hle) s.2.1)
  have h1 : (s : ℝ) ≠ 1 := fun h ↦ h1' (le_antisymm s'.2.2 (h ▸ hle))
  simp only [h0, h1, h0', h1', ite_false]
  have hs0 : 0 < (s : ℝ) := lt_of_le_of_ne s.2.1 (Ne.symm h0)
  have hs1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 h1
  have hs1' : (s' : ℝ) < 1 := lt_of_le_of_ne s'.2.2 h1'
  refine EReal.coe_le_coe_iff.mpr (Real.log_le_log (div_pos hs0 (by linarith)) ?_)
  exact div_le_div₀ (by linarith) hle (by linarith) (by linarith)

private theorem stripEndParamFun_surjective : Function.Surjective stripEndParamFun := by
  intro e
  induction e using EReal.rec with
  | bot => exact ⟨0, by simp [stripEndParamFun]⟩
  | top => exact ⟨1, by simp [stripEndParamFun]⟩
  | coe r =>
    have h : 0 < Real.exp (-r) := Real.exp_pos _
    have h1 : (0 : ℝ) < 1 + Real.exp (-r) := by linarith
    let s : ℝ := 1 / (1 + Real.exp (-r))
    have hs0 : 0 < s := by positivity
    have hs1 : s < 1 := by
      rw [div_lt_one h1]
      linarith
    refine ⟨⟨s, hs0.le, hs1.le⟩, ?_⟩
    have hlog : Real.log (s / (1 - s)) = r := by
      have h1s : 1 - s = Real.exp (-r) / (1 + Real.exp (-r)) := by
        simp only [s]
        field_simp
        ring
      rw [h1s, div_div_div_cancel_right₀ h1.ne', one_div, ← Real.exp_neg, neg_neg]
      exact Real.log_exp r
    simp only [stripEndParamFun, hs0.ne', hs1.ne, ite_false, hlog]

/-- The monotone continuous surjection of the unit interval onto `EReal` used to read the
compactified strip on the unit square. -/
def stripEndParam : C(unitInterval, EReal) :=
  ⟨stripEndParamFun, stripEndParamFun_monotone.continuous_of_surjective
    stripEndParamFun_surjective⟩

theorem stripEndParam_zero : stripEndParam 0 = ⊥ := by
  simp [stripEndParam, stripEndParamFun]

theorem stripEndParam_one : stripEndParam 1 = ⊤ := by
  simp [stripEndParam, stripEndParamFun]

end EndParameter

section Compact

variable {M : Type} [TopologicalSpace M] {L : Fin 2 → Set M} {xm xp : M}

/-- The labelled square of a compactified strip: the compactification read through
`stripEndParam` in the infinite coordinate. -/
def compactStripSquare (v : C(EReal × Icc (0 : ℝ) 1, M)) (hvm : ∀ t, v (⊥, t) = xm)
    (hvp : ∀ t, v (⊤, t) = xp) (hv₀ : ∀ e, v (e, 0) ∈ L 0) (hv₁ : ∀ e, v (e, 1) ∈ L 1) :
    LabelledSquare L xm xp where
  toContinuousMap := v.comp (stripEndParam.prodMap (ContinuousMap.id _))
  mem_bottom s := hv₀ _
  mem_top s := hv₁ _
  apply_left t := by
    change v (stripEndParam 0, t) = xm
    rw [stripEndParam_zero, hvm]
  apply_right t := by
    change v (stripEndParam 1, t) = xp
    rw [stripEndParam_one, hvp]

/-- **The relative class of a strip**, defined from its compactification. -/
def compactStripClass (v : C(EReal × Icc (0 : ℝ) 1, M)) (hvm : ∀ t, v (⊥, t) = xm)
    (hvp : ∀ t, v (⊤, t) = xp) (hv₀ : ∀ e, v (e, 0) ∈ L 0) (hv₁ : ∀ e, v (e, 1) ∈ L 1) :
    PolygonClass (TopCat.of M) L :=
  (compactStripSquare v hvm hvp hv₀ hv₁).polygonClass

/-- Two labelled squares are homotopic through labelled squares with the same constant vertical
edges. -/
def LabelledSquare.LabelledHomotopic (w₀ w₁ : LabelledSquare L xm xp) : Prop :=
  ∃ H : w₀.toContinuousMap.Homotopy w₁.toContinuousMap,
    (∀ τ s, H (τ, (s, 0)) ∈ L 0) ∧ (∀ τ s, H (τ, (s, 1)) ∈ L 1) ∧
      (∀ τ t, H (τ, (0, t)) = xm) ∧ ∀ τ t, H (τ, (1, t)) = xp

theorem LabelledSquare.LabelledHomotopic.polygonClass_eq {w₀ w₁ : LabelledSquare L xm xp}
    (h : w₀.LabelledHomotopic w₁) : w₀.polygonClass = w₁.polygonClass := by
  obtain ⟨H, h₀, h₁, hm, hp⟩ := h
  exact LabelledSquare.polygonClass_eq_of_homotopy w₀ w₁ H h₀ h₁ hm hp

end Compact

section SmoothSquare

variable {E H M F H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {L : Fin 2 → Set M} [∀ j, ChartedSpace H' (L j)] {xm xp : M}

variable (I I' L xm xp) in
/-- A labelled square that is the restriction of a map of the plane smooth near the unit square,
whose bottom and top edges are restrictions of curves in the labels smooth near the unit
interval. -/
structure SmoothLabelledSquare where
  /-- The underlying labelled square. -/
  toLabelledSquare : LabelledSquare L xm xp
  /-- The map of the plane. -/
  map : ℝ × ℝ → M
  /-- An open set containing the unit square on which the map is smooth. -/
  domain : Set (ℝ × ℝ)
  isOpen_domain : IsOpen domain
  unitSquare_subset : unitSquare ⊆ domain
  contMDiffOn_map : ContMDiffOn P I ∞ map domain
  apply_eq : ∀ p, toLabelledSquare.toContinuousMap p = map (p.1, p.2)
  /-- The bottom edge curve in the first label. -/
  bottomCurve : ℝ → L 0
  /-- An open set containing the unit interval on which the bottom curve is smooth. -/
  bottomDomain : Set ℝ
  isOpen_bottomDomain : IsOpen bottomDomain
  Icc_subset_bottomDomain : Icc 0 1 ⊆ bottomDomain
  contMDiffOn_bottomCurve : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ bottomCurve bottomDomain
  bottomCurve_eq :
    ∀ s : unitInterval, (bottomCurve s : M) = toLabelledSquare.toContinuousMap (s, 0)
  /-- The top edge curve in the second label. -/
  topCurve : ℝ → L 1
  /-- An open set containing the unit interval on which the top curve is smooth. -/
  topDomain : Set ℝ
  isOpen_topDomain : IsOpen topDomain
  Icc_subset_topDomain : Icc 0 1 ⊆ topDomain
  contMDiffOn_topCurve : ContMDiffOn 𝓘(ℝ, ℝ) I' ∞ topCurve topDomain
  topCurve_eq :
    ∀ s : unitInterval, (topCurve s : M) = toLabelledSquare.toContinuousMap (s, 1)

namespace SmoothLabelledSquare

variable (W : SmoothLabelledSquare I I' L xm xp)

/-- The smooth ambient two-chain of a smooth labelled square. -/
def ambientChain : (SSet.chainComplex (smoothSingularSubcomplex I M : SSet) Zₘ).X 2 :=
  squareSmoothChain W.isOpen_domain W.unitSquare_subset W.contMDiffOn_map

/-- The smooth labelled sides: the bottom edge on the first label and minus the top edge on the
second label. -/
def sides (j : Fin 2) : (SSet.chainComplex (smoothSingularSubcomplex I' (L j) : SSet) Zₘ).X 1 :=
  Fin.cases
    (((smoothSingularSubcomplex I' (L 0) : SSet).ιChainComplex (R := Zₘ)
      (intervalEdge W.isOpen_bottomDomain W.Icc_subset_bottomDomain
        W.contMDiffOn_bottomCurve)).hom 1)
    (Fin.cases (-((smoothSingularSubcomplex I' (L 1) : SSet).ιChainComplex (R := Zₘ)
      (intervalEdge W.isOpen_topDomain W.Icc_subset_topDomain W.contMDiffOn_topCurve)).hom 1)
      fun i ↦ i.elim0) j

/-- The class of a smooth labelled square is represented by its smooth chains. -/
theorem polygonClass_eq_ofChains :
    W.toLabelledSquare.polygonClass = PolygonClass.ofChains (X := TopCat.of M) L
      ((PolygonClass.smoothChainInclusion (N := M) I).f 2 W.ambientChain)
      (PolygonClass.side (X := TopCat.of M) L 0 1
          ((PolygonClass.smoothChainInclusion (N := L 0) I').f 1 (W.sides 0)) +
        PolygonClass.side (X := TopCat.of M) L 1 1
          ((PolygonClass.smoothChainInclusion (N := L 1) I').f 1 (W.sides 1))) := by
  have hb := smoothChainInclusion_intervalEdge W.isOpen_bottomDomain
    W.Icc_subset_bottomDomain W.contMDiffOn_bottomCurve W.toLabelledSquare.bottomPath fun z ↦
      Subtype.ext (by rw [LabelledSquare.coe_bottomPath, ← W.bottomCurve_eq, coe_simplexWeight])
  have ht := smoothChainInclusion_intervalEdge W.isOpen_topDomain
    W.Icc_subset_topDomain W.contMDiffOn_topCurve W.toLabelledSquare.topPath fun z ↦
      Subtype.ext (by rw [LabelledSquare.coe_topPath, ← W.topCurve_eq, coe_simplexWeight])
  change _ = PolygonClass.ofChains (X := TopCat.of M) L
      ((PolygonClass.smoothChainInclusion (N := M) I).f 2
        (squareSmoothChain W.isOpen_domain W.unitSquare_subset W.contMDiffOn_map)) _
  rw [LabelledSquare.polygonClass_eq,
    smoothChainInclusion_squareSmoothChain _ _ _ _ W.apply_eq]
  change _ = PolygonClass.ofChains (X := TopCat.of M) L _
    (PolygonClass.side (X := TopCat.of M) L 0 1 ((PolygonClass.smoothChainInclusion I').f 1
        (((smoothSingularSubcomplex I' (L 0) : SSet).ιChainComplex (R := Zₘ)
          (intervalEdge W.isOpen_bottomDomain W.Icc_subset_bottomDomain
            W.contMDiffOn_bottomCurve)).hom 1)) +
      PolygonClass.side (X := TopCat.of M) L 1 1 ((PolygonClass.smoothChainInclusion I').f 1
        (-((smoothSingularSubcomplex I' (L 1) : SSet).ιChainComplex (R := Zₘ)
          (intervalEdge W.isOpen_topDomain W.Icc_subset_topDomain
            W.contMDiffOn_topCurve)).hom 1)))
  rw [map_neg, map_neg, hb, ht, sub_eq_add_neg, sub_eq_add_neg]

end SmoothLabelledSquare

end SmoothSquare

section Energy

variable {E H M F H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {L : Fin 2 → Set M}
  [∀ j, ChartedSpace H' (L j)] [∀ j, SigmaCompactSpace (L j)] [∀ j, IsManifold I' ∞ (L j)]

local notation "S" => Set.prod (Set.univ : Set ℝ) (Set.Icc (0 : ℝ) 1)

/-- **Energy of a strip as the area of its relative class.** Let `u` be a tame pseudoholomorphic
strip of finite energy with compactification `v` and constant ends `xm`, `xp`. Suppose that
`W n` is a smooth capped exhaustion: smooth labelled squares, each homotopic through labelled
squares to the compactified strip, whose square integrals differ from the strip-window
integrals over `[a n, b n] × [0, 1]` by a sequence tending to zero. Then the normalized energy of
`u` is the symplectic area of the relative class `[u]` of the compactified strip.

The representation hypothesis of `stripMetricEnergy_toReal_eq_polygonArea_of_exhaustion` is
discharged by homotopy invariance and the smooth representation of each square, and its cap
hypothesis by the rectangle-to-simplex comparison. -/
theorem stripMetricEnergy_toReal_eq_areaEvaluation_compactStripClass
    {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M} {u : ℝ × ℝ → M}
    (hclosed : mextDeriv σ.val = 0)
    (hSmooth : ∀ j, ContMDiff I' I ∞ (Subtype.val : L j → M))
    (hVan : ∀ j, mpullback I' I (Subtype.val : L j → M) σ.val = 0)
    (hJ : σ.Tames J) (hsm : ContMDiffOn P I 1 u S)
    (hu : ∀ z ∈ S,
      IsPseudoholomorphicWithinAt (SmoothAlmostComplexStructure.product ℝ) J u S z)
    (hfin : stripMetricEnergy σ J u ≠ ⊤)
    {xm xp : M} (v : C(EReal × Icc (0 : ℝ) 1, M)) (hvm : ∀ t, v (⊥, t) = xm)
    (hvp : ∀ t, v (⊤, t) = xp) (hv₀ : ∀ e, v (e, 0) ∈ L 0) (hv₁ : ∀ e, v (e, 1) ∈ L 1)
    (W : ℕ → SmoothLabelledSquare I I' L xm xp)
    (hW : ∀ n, (W n).toLabelledSquare.LabelledHomotopic
      (compactStripSquare v hvm hvp hv₀ hv₁))
    {a b : ℕ → ℝ} (ha : Tendsto a atTop atBot) (hb : Tendsto b atTop atTop)
    (hcap : Tendsto (fun n ↦ (∫ z in unitSquare, planeAreaDensity σ.val (W n).map z) -
      ∫ z in Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1, stripSymplecticAreaDensity σ u z) atTop (𝓝 0)) :
    (stripMetricEnergy σ J u).toReal = PolygonClass.areaEvaluation L σ hclosed hSmooth hVan
      (compactStripClass v hvm hvp hv₀ hv₁) := by
  refine stripMetricEnergy_toReal_eq_polygonArea_of_exhaustion hclosed hSmooth hVan hJ hsm hu
    hfin _ ha hb (fun n ↦ (W n).ambientChain) (fun n ↦ (W n).sides) (fun n ↦ ?_) ?_
  · rw [compactStripClass, ← (hW n).polygonClass_eq, (W n).polygonClass_eq_ofChains]
  · refine hcap.congr fun n ↦ ?_
    rw [SmoothLabelledSquare.ambientChain, integrationIntCochain_squareSmoothChain]

end Energy

end JainFirst
