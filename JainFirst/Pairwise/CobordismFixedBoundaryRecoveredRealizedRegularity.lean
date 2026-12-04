module

public import JainFirst.Pairwise.CobordismFixedBoundaryRestrictedJointRealization
public import JainFirst.Pairwise.CobordismFixedBoundaryNormedJointRecoveredRegularity
import all JainFirst.NativeInterface.V2.Data

/-! The exact original chart is realized and populated from the actual
native weighted topology, rather than assuming either object. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "q" => (fun z : Point ↦ (stripParameter (Prod.fst z), chordParameter (Prod.snd z)))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  [I.Boundaryless] [FiniteDimensional ℝ B₀] [FiniteDimensional ℝ B₁]
  [I₀.Boundaryless] [I₁.Boundaryless] [IsManifold I₀ ∞ N₀] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ}
  {input output : HamiltonianChord A (range j₀) (range j₁)} {u : Strip A input output}
  {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}

local notation "planes" => cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper

variable {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  {B : Λ → StripData form} {a₀ : Λ}

local notation "State" => StripW1p δ planes 4

variable {P : Λ → StripLp (E := E) 4} {L : Λ →L[ℝ] StripLp (E := E) 4}
  {K : Set (ℝ × M)} {margin : ℝ}

omit [I.Boundaryless] in
private theorem cobordismFixedBoundary_exists_restrictedRealizedNeighborhood
    {tracePlanes : Bool → ℝ → Submodule ℝ E}
    (C' : CobordismFixedBoundarySpatialSectionData A T δ tracePlanes)
    (hPlanes : tracePlanes = planes)
    (J : CobordismFixedBoundaryNormedJointSection u C' B a₀ P L K margin)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    (hδ₀ : 0 < δ)
    (hFred : C'.linearization.IsFredholm) (hOn : Surjective (C'.linearization.coprod L))
    : ∃ U : Set (StripW1p δ tracePlanes 4), IsOpen U ∧ (0 : (StripW1p δ tracePlanes 4)) ∈ U ∧
      ∃ V : Set ((StripW1p δ tracePlanes 4) × Λ), IsOpen V ∧ ((0 : (StripW1p δ tracePlanes 4)), a₀) ∈ V ∧
        ∃ Bad : Set Λ, IsClosed Bad ∧ IsNowhereDense Bad ∧
          ∀ {a : Λ} {left right : HamiltonianChord (B a) (range j₀) (range j₁)}
            (v : Strip (B a) left right) {b : (StripW1p δ tracePlanes 4)}, (b,a) ∈ V → a ∉ Bad →
            b ∈ C'.S.core → b ∈ U → C'.S.map b = v.map →
              ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane j₀)
                (cobordismFixedBoundary_embeddingBrane j₁) δ v := by
  subst tracePlanes
  obtain ⟨rN,hrN,_,C₀,hC₀,hN⟩ := T.exists_uniform_weightedFrameNorm hi C'.S C'.compactTube_eq
  let r := min rN J.radius
  let U : Set State := C'.S.fullBoundedValue ⁻¹' ball 0 r
  have hrJ : r ≤ J.radius := min_le_right _ _
  have hrS : r ≤ min C'.S.radius T.radius :=
    le_min (hrJ.trans J.radius_state) (hrJ.trans J.radius_geometric)
  obtain ⟨hLeft,hRight⟩ := cobordismFixedBoundary_originalWeightedTube_sideTangents
    F T u.atLower u.atUpper hδ₀.le C'.S C'.compactTube_eq hrS
  have hNorm : ∃ K : ℝ, 0 < K ∧ ∀ b, C'.S.fullBoundedValue b ∈ ball 0 r →
      ∀ w ∈ closedStrip, ∀ v,
        ‖C'.S.frame b w v‖ ≤ K * ‖tangentSpaceCastModel I (stripMap (C'.S.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (C'.S.map b) w) v‖ ≤ K * ‖C'.S.frame b w v‖ :=
    ⟨C₀,hC₀,fun b hb ↦ hN b (ball_subset_ball (min_le_left _ _) hb)⟩
  have hLower : (cobordismFixedBoundary_embeddingBrane j₀).support = range j₀ := rfl
  have hUpper : (cobordismFixedBoundary_embeddingBrane j₁).support = range j₁ := rfl
  obtain ⟨V,hV,hV₀,Bad,hClosed,hThin,hApply⟩ :=
    J.exists_actualRegular_on_restrictedRepresentations
      (cobordismFixedBoundary_embeddingBrane j₀) (cobordismFixedBoundary_embeddingBrane j₁)
      hLower hUpper hδ₀ hrJ hLeft hRight hNorm hFred hOn
  have hU : IsOpen U := isOpen_ball.preimage C'.S.fullBoundedValue.continuous
  have hU₀ : (0 : State) ∈ U := by
    change C'.S.fullBoundedValue 0 ∈ ball 0 r
    rw [map_zero]
    exact mem_ball_self (lt_min hrN J.radius_pos)
  refine ⟨U,hU,hU₀,V,hV,hV₀,Bad,hClosed,hThin,?_⟩
  intro a left right v b hv hBad hb hu hm
  exact hApply v hv hBad ⟨hb,hu⟩ hm

/-- Around a genuinely visited original Fredholm chart, use the same
compactified tube, exact curved boundaries and joint residual to obtain
state regularity of nearby actual strips away from one nowhere-dense set. -/
theorem exists_cobordismFixedBoundary_recoveredNativeRegularity_of_jointSection
    {tracePlanes : Bool → ℝ → Submodule ℝ E}
    (C' : CobordismFixedBoundarySpatialSectionData A T δ tracePlanes)
    (hPlanes : tracePlanes = planes)
    (J : CobordismFixedBoundaryNormedJointSection u C' B a₀ P L K margin)
    (hi : ∀ (x : M) (v : TangentSpace I x),
      ‖mvfderiv I i x v‖ = ‖tangentSpaceCastModel I x v‖)
    (hδ₀ : 0 < δ)
    (hFred : C'.linearization.IsFredholm) (hOn : Surjective (C'.linearization.coprod L))
    {x : Bool → M} {rate B₀' : ℝ} (hδ : δ < rate) (hRate : 0 ≤ rate) (hB : 0 ≤ B₀')
    (huEnd : ∀ out, CobordismFixedBoundaryEndReadoutJets I (stripMap u.map) (x out) out rate)
    (hMatrix : ∀ z ∈ closedStrip, ‖fderivWithin ℝ (stripMap F.matrix) closedStrip z‖ ≤ B₀') :
    let lower := cobordismFixedBoundary_embeddingBrane j₀
    let upper := cobordismFixedBoundary_embeddingBrane j₁
    ∃ (η εw r : ℝ) (Bad : Set Λ), 0 < η ∧ 0 < εw ∧ 0 < r ∧
      IsClosed Bad ∧ IsNowhereDense Bad ∧
      ∀ {a : Λ} {left right : HamiltonianChord (B a) (range j₀) (range j₁)}
        (v : Strip (B a) left right),
        ‖a - a₀‖ < r → a ∉ Bad →
        (∀ out, CobordismFixedBoundaryEndReadoutJets I (stripMap v.map) (x out) out rate) →
        let b : Point → W := fun z ↦ i (stripMap v.map z) - i (stripMap u.map z)
        (∀ z ∈ closedStrip, ‖b z‖ ≤ η) →
        ∀ hb : MemLp (stripJet δ b) 4 (volume.restrict openStrip),
          ‖hb.toLp (stripJet δ b)‖ < εw → ActualStripStateRegular lower upper δ v := by
  obtain ⟨U,hU,hU₀,V,hV,hV₀,Bad,hClosed,hThin,hApply⟩ :=
    cobordismFixedBoundary_exists_restrictedRealizedNeighborhood
      (i := i) (j₀ := j₀) (j₁ := j₁) (A := A) (δ := δ) (input := input) (output := output)
      (u := u) (F := F) (T := T) (B := B) (a₀ := a₀) (P := P) (L := L) (K := K) (margin := margin)
      (tracePlanes := tracePlanes) (C' := C') (hPlanes := hPlanes) (J := J) (hi := hi)
      (hδ₀ := hδ₀) (hFred := hFred) (hOn := hOn)
  subst tracePlanes
  let lower := cobordismFixedBoundary_embeddingBrane j₀
  let upper := cobordismFixedBoundary_embeddingBrane j₁
  exact exists_cobordismFixedBoundary_actualStripStateRegular_of_coordinateNeighborhood
    (i := i) (j₀ := j₀) (j₁ := j₁) (A := A) (δ := δ) (input := input) (output := output)
    (u := u) (F := F) (T := T) (B := B) (a₀ := a₀) C'.S C'.compactTube_eq U hU hU₀ lower upper
    ⟨V,hV,hV₀,Bad,hClosed,hThin,by
      intro a left right v b hv hBad hb hm
      exact hApply v hv hBad hb.1 hb.2 hm⟩
    (x := x) (rate := rate) (B₀' := B₀') hδ hRate hB huEnd hMatrix

end JainFirst.Pairwise
