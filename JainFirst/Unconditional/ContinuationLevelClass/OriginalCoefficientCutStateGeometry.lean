module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalCoefficientCutState


/-! An explicit construction state for coefficient-class postorder cuts.

The cut is always the entire physical circle or signed boundary
rectangle belonging to the same original node and radius. A state stores
continuous squares, growing/slow schedules, their actual cap and exterior
errors, both full end paths, and the exact processed-node coefficient sum.
It contains no next-cut callback and no equation for modified squares.
-/

@[expose] public noncomputable section

open CategoryTheory Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology BigOperators

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer Floer.V4 StripCompactness ContinuationBubbles StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI
local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M Wret ι : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Wret] [NormedSpace ℝ Wret]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lo hi : Set M} {loRoot hiRoot : ι → Set M} {lower upper : CI → Set M} {input output : C(CI,M)}
  {u : ℕ → ContinuationStrip D lower upper input output}
  {data : ι → ContinuationData form} {site : ι → R2}
  {filled : ι → M} {K' : ι → Set M}
  {δ₀ δ : ℝ} {NSeed N L₀ : ℕ}
  {P₀ : PhysicalAffinePacking u δ₀ NSeed} {P : PhysicalAffinePacking u δ N}
  {Q₀ : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P₀}
  {Q : FrozenPayloadPackingTrimmed data site loRoot hiRoot K' P}
  {R : FrozenPayloadTrimmedPackingRetains Q₀ Q}
  {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}

/-- Every point of the literal full cut belongs to the original closed strip. -/
theorem originalNodeFullPhysicalCut_mem_strip
    {edge : Option Bool} {c z : ℂ} {width : ℝ}
    (hz : z ∈ originalNodeFullPhysicalCut edge c width) :
    L z ∈ Floer.closedStrip := hz.1

/-- The full signed rectangle has the same physical two-radius bound
as the full circle. The literal boundary center is explicit. -/
theorem originalNodeFullPhysicalCut_support
    (edge : Option Bool) (c : ℂ) (width : ℝ)
    (hWidth : width ∈ Icc (0:ℝ) 1)
    (hLiteral : match edge with
      | none => True
      | some false => c.im = 0
      | some true => c.im = 1)
    {z : ℂ} (hz : z ∈ originalNodeFullPhysicalCut edge c width) :
    dist z c ≤ 2*width := by
  cases edge with
  | none => exact hz.2.trans (by linarith only [hWidth.1])
  | some top =>
    cases top with
    | false =>
      have hCenter : c = (c.re:ℂ) := by
        apply Complex.ext
        · rfl
        · exact hLiteral
      have h := native_lower_cut_support_radius_le
        (s := c.re) (a := 1) (R := width)
        (by simpa only [one_mul] using hWidth) hz.1
        (by simpa only [one_mul] using hz.2)
      calc
        dist z c = dist z (c.re:ℂ) := congrArg (dist z) hCenter
        _ ≤ 2*width := by simpa only [one_mul] using h
    | true =>
      have hCenter : c = (c.re:ℂ)+Complex.I := by
        apply Complex.ext
        · simp only [Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero]
        · simpa only [Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add] using hLiteral
      have h := native_upper_cut_support_radius_le
        (s := c.re) (a := 1) (R := width)
        (by simpa only [one_mul] using hWidth) hz.1
        (by simpa only [one_mul] using hz.2)
      calc
        dist z c = dist z ((c.re:ℂ)+Complex.I) := congrArg (dist z) hCenter
        _ ≤ 2*width := by simpa only [one_mul] using h

/-- A physical ball around the literal center lies in the entire
signed rectangle or circle, including every seam point. -/
theorem originalNodeFullPhysicalCut_contains_ball
    (edge : Option Bool) (c : ℂ) (width : ℝ)
    (hWidth : width ∈ Icc (0:ℝ) 1)
    (hLiteral : match edge with
      | none => True
      | some false => c.im = 0
      | some true => c.im = 1)
    {z : ℂ} (hStrip : z.im ∈ Icc (0:ℝ) 1) (hBall : dist z c ≤ width) :
    z ∈ originalNodeFullPhysicalCut edge c width := by
  cases edge with
  | none => exact ⟨hStrip,hBall⟩
  | some top =>
    cases top with
    | false =>
      have hCenter : c = (c.re:ℂ) := by
        apply Complex.ext
        · rfl
        · exact hLiteral
      have h := native_lower_ball_mem_cut (s := c.re) (a := 1) (R := width)
        (by simpa only [one_mul] using hWidth) hStrip
        (by simpa only [one_mul,← hCenter] using hBall)
      exact ⟨hStrip,by simpa only [one_mul] using h⟩
    | true =>
      have hCenter : c = (c.re:ℂ)+Complex.I := by
        apply Complex.ext
        · simp only [Complex.add_re,Complex.ofReal_re,Complex.I_re,add_zero]
        · simpa only [Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add] using hLiteral
      have h := native_upper_ball_mem_cut (s := c.re) (a := 1) (R := width)
        (by simpa only [one_mul] using hWidth) hStrip
        (by simpa only [one_mul,← hCenter] using hBall)
      exact ⟨hStrip,by simpa only [one_mul] using h⟩

/-- Outside the full cut, the actual closed circle or rectangle exterior
is retained, with no omitted seam or substituted punctured test set. -/
theorem originalNodeFullPhysicalCut_exterior
    (edge : Option Bool) (c z : ℂ) (width : ℝ)
    (hStrip : z.im ∈ Icc (0:ℝ) 1)
    (hOutside : z ∉ originalNodeFullPhysicalCut edge c width) :
    match edge with
    | none => width ≤ dist z c
    | some false =>
        (stripParameter z.re,chordParameter z.im) ∈
          lowerRectangleExterior (stripParameter (c.re-width))
            (stripParameter (c.re+width)) (chordParameter width)
    | some true =>
        (stripParameter z.re,chordParameter z.im) ∈
          upperRectangleExterior (stripParameter (c.re-width))
            (stripParameter (c.re+width)) (chordParameter (1-width)) := by
  cases edge with
  | none => exact le_of_not_ge fun h ↦ hOutside ⟨hStrip,h⟩
  | some top =>
    cases top with
    | false =>
      rcases nativeLowerDiscRectangle_or_exterior c.re 1 width
        (stripParameter z.re,chordParameter z.im) with hIn | hOut
      · exact (hOutside ⟨hStrip,by simpa only [nativeLowerDiscRectangle,one_mul] using hIn⟩).elim
      · simpa only [nativeLowerDiscExterior,one_mul] using hOut
    | true =>
      by_cases hl : stripParameter z.re ≤ stripParameter (c.re-width)
      · exact Or.inl (Or.inl ⟨hl,mem_univ _⟩)
      by_cases hr : stripParameter (c.re+width) ≤ stripParameter z.re
      · exact Or.inl (Or.inr ⟨hr,mem_univ _⟩)
      by_cases ht : chordParameter z.im ≤ chordParameter (1-width)
      · exact Or.inr ⟨mem_univ _,ht⟩
      exact (hOutside ⟨hStrip,
        ⟨⟨le_of_not_ge hl,le_of_not_ge hr⟩,le_of_not_ge ht⟩⟩).elim

namespace CoefficientForestCutState

variable {actual : FrozenPayloadPackingActualMaps level a R}
  {T : OriginalRescaledMatchedBubbleTrees P
    (fun z ↦ ⟨data z,site z,loRoot z,hiRoot z,filled z⟩)}
  {hLo : ∀ r,loRoot r ⊆ lo} {hHi : ∀ r,hiRoot r ⊆ hi}
  {hOriginalLo : ∀ n x,(u n).map (x,0) ∈ lo}
  {hOriginalHi : ∀ n x,(u n).map (x,1) ∈ hi}
  {done : Finset (Fin N)} {σ : ℕ → ℕ}
  (S : CoefficientForestCutState actual T hLo hHi hOriginalLo hOriginalHi done σ)

/-- The stored schedules and original chart shape discharge the full
physical support input of actual parent restoration. -/
theorem support :
    ∀ᶠ n in atTop,∀ j,
      (j ∈ done ∧ ∀ parent,T.forest.IsParent parent j → parent ∉ done) →
      ∀ z ∈ originalForestPhysicalCut actual σ S.radius j n,
        dist z (P.center j (σ n)) ≤ (2*S.radius j n)*|P.scale j (σ n)| := by
  classical
  refine Filter.eventually_all.2 fun j ↦ ?_
  by_cases hj : j ∈ done ∧ ∀ parent,T.forest.IsParent parent j → parent ∉ done
  · have hLiteral : ∀ᶠ n in atTop,
        match (actual.shapes.shape j).edge with
        | none => True
        | some false => (P.center j (σ n)).im = 0
        | some true => (P.center j (σ n)).im = 1 := by
      cases hEdge : (actual.shapes.shape j).edge with
      | none => exact Eventually.of_forall fun _ ↦ True.intro
      | some top =>
        have h := S.clock_strict.tendsto_atTop.eventually
          ((actual.shapes.shape j).literalEdge top hEdge)
        cases top with
        | false =>
          filter_upwards [h] with n hn
          have hZero : (P.center j (σ n)).im = 0 := hn
          simpa only [hEdge] using hZero
        | true =>
          filter_upwards [h] with n hn
          have hOne : (P.center j (σ n)).im = 1 := hn
          simpa only [hEdge] using hOne
    filter_upwards [hLiteral,
      (S.physical_small j hj).eventually (Iio_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))]
      with n hLit hSize _ z hz
    have hWidth : S.radius j n*|P.scale j (σ n)| ∈ Icc (0:ℝ) 1 :=
      ⟨mul_nonneg (S.radius_nonneg j n) (abs_nonneg _),hSize.le⟩
    simpa only [mul_assoc] using
      originalNodeFullPhysicalCut_support (actual.shapes.shape j).edge
        (P.center j (σ n)) (S.radius j n*|P.scale j (σ n)|) hWidth hLit hz
  · exact Eventually.of_forall fun _ hFalse ↦ (hj hFalse).elim

/-- The canonical cuts discharge the exact full-exterior input of
actual original parent convergence at every index. -/
theorem exterior_readback (n : ℕ) (j : Fin N) (z : ℂ)
    (hStrip : L z ∈ Floer.closedStrip)
    (hOutside : z ∉ originalForestPhysicalCut actual σ S.radius j n) :
    match (actual.shapes.shape j).edge with
    | none => S.radius j n*|P.scale j (σ n)| ≤
        interiorPhysicalRadius (P.center j (σ n)).re (P.center j (σ n)).im (L z)
    | some top => (stripParameter z.re,chordParameter z.im) ∈
        if top then nativeUpperDiscExterior (P.center j (σ n)).re
          |P.scale j (σ n)| (S.radius j n)
        else nativeLowerDiscExterior (P.center j (σ n)).re
          |P.scale j (σ n)| (S.radius j n) := by
  cases hEdge : (actual.shapes.shape j).edge with
  | none =>
    have hOutside' : z ∉ originalNodeFullPhysicalCut none
        (P.center j (σ n)) (S.radius j n*|P.scale j (σ n)|) := by
      simpa only [originalForestPhysicalCut,hEdge] using hOutside
    have h := originalNodeFullPhysicalCut_exterior none
      (P.center j (σ n)) z (S.radius j n*|P.scale j (σ n)|) hStrip hOutside'
    simpa only [interiorPhysicalRadius_eq_native_norm,dist_eq_norm] using h
  | some top =>
    cases top with
    | false =>
      have hOutside' : z ∉ originalNodeFullPhysicalCut (some false)
          (P.center j (σ n)) (S.radius j n*|P.scale j (σ n)|) := by
        simpa only [originalForestPhysicalCut,hEdge] using hOutside
      have h := originalNodeFullPhysicalCut_exterior (some false)
        (P.center j (σ n)) z (S.radius j n*|P.scale j (σ n)|) hStrip hOutside'
      change (stripParameter z.re,chordParameter z.im) ∈
        nativeLowerDiscExterior (P.center j (σ n)).re
          |P.scale j (σ n)| (S.radius j n)
      simpa only [nativeLowerDiscExterior,mul_comm] using h
    | true =>
      have hOutside' : z ∉ originalNodeFullPhysicalCut (some true)
          (P.center j (σ n)) (S.radius j n*|P.scale j (σ n)|) := by
        simpa only [originalForestPhysicalCut,hEdge] using hOutside
      have h := originalNodeFullPhysicalCut_exterior (some true)
        (P.center j (σ n)) z (S.radius j n*|P.scale j (σ n)|) hStrip hOutside'
      change (stripParameter z.re,chordParameter z.im) ∈
        nativeUpperDiscExterior (P.center j (σ n)).re
          |P.scale j (σ n)| (S.radius j n)
      simpa only [nativeUpperDiscExterior,mul_comm] using h

end CoefficientForestCutState

end JainFirst.Unconditional.ContinuationLevelClass

#print axioms JainFirst.Unconditional.ContinuationLevelClass.originalNodeFullPhysicalCut_mem_strip
#print axioms JainFirst.Unconditional.ContinuationLevelClass.originalNodeFullPhysicalCut_support
#print axioms JainFirst.Unconditional.ContinuationLevelClass.originalNodeFullPhysicalCut_exterior
#print axioms JainFirst.Unconditional.ContinuationLevelClass.CoefficientForestCutState.support
#print axioms JainFirst.Unconditional.ContinuationLevelClass.CoefficientForestCutState.exterior_readback

#print axioms JainFirst.Unconditional.ContinuationLevelClass.originalNodeFullPhysicalCut_contains_ball
