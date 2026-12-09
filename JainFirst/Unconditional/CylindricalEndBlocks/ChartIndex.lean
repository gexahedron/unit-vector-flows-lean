module

public import JainFirst.Unconditional.CylindricalEndBlocks.Carriers
public import JainFirst.Unconditional.CylindricalEndBlocks.IndexSplit
public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformZeroIndex
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.Main
public import JainFirst.Unconditional.CrossBlock.Interface
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity

/-!
# Chart-transport index invariance `(D) = (E)` and zero-weight frame independence `(A) = (B)`

1. **`(D) = (E)`:** `transportChart` retains the literal `sectionMap` (`rfl`), and
   `modelChangeChart` conjugates `fderiv ℝ c.sectionMap b` on both sides by continuous linear
   equivalences (`compLpEquiv` and `(modelChangeW Lm c).symm`), preserving `IsFredholm`,
   `Surjective`, and integer `index` from `Q.data p (endIndex edge s k)` to
   `endsCompactData edge (Q.data p) s k` (`endFrameTransport_preserves_index`).
2. **Feature lifting:** reverse of `Compact.compactFeatures_bound`
   (`fullFeatures_bound_of_compact`).
3. **`(A) = (B)`:** applying `mixedStageCobordismRelativeActualZeroWeightDifference_eq_disc`
   with `v = u` proves any two zero-weight spatial sections on the **same** strip with
   `MixedStageCobordismRelativeNativeRoundProfile` frames have identical integer Fredholm index
   (`zeroWeight_frame_index_eq`, `levelIndex_eq_zeroWeight_section_index`).
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Filter Function Manifold MeasureTheory Set TauCeti
  Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalEndBlocks

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport
  JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport
  JainFirst.Unconditional.CrossBlock

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 512

local instance endBlocksChartFactFourInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance endBlocksChartVec3FactInst : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨by simp [Vec3]⟩
local instance endBlocksChartSphereManifoldInst : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance endBlocksChartProductManifoldInst {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "Square" => ChordInterval × ChordInterval
local notation "μS" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-! ## Section 1: `(D) = (E)` — Chart transport and model change preserve Fredholm index -/

section ChartIndexInvariance

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {A A' : StripData form} {L₀ L₁ L₀' L₁' : Set M}
  {x y : HamiltonianChord A L₀ L₁} {x' y' : HamiltonianChord A' L₀' L₁'}
  (ψ : ℝ → M → M) (e : ∀ (t : ℝ) (z : M), TangentSpace I z ≃L[ℝ] TangentSpace I (ψ t z))
  (Φ : C(Square, M) → C(Square, M))
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}

/-- `transportChart` retains the literal `sectionMap`, so its Fréchet derivative is unchanged. -/
theorem transportChart_fderiv_eq (c : StripSectionChart A' x' y' p δ)
    (b : StripW1p δ c.planes p) :
    fderiv ℝ (transportChart (x := x) (y := y) ψ e Φ c).sectionMap b =
      fderiv ℝ c.sectionMap b :=
  rfl

/-- `transportChart` preserves `IsFredholm`, `Surjective`, and the integer Fredholm index. -/
theorem transportChart_index_eq (c : StripSectionChart A' x' y' p δ)
    (b : StripW1p δ c.planes p) :
    ((fderiv ℝ (transportChart (x := x) (y := y) ψ e Φ c).sectionMap b).IsFredholm ↔
        (fderiv ℝ c.sectionMap b).IsFredholm) ∧
      (Surjective (fderiv ℝ (transportChart (x := x) (y := y) ψ e Φ c).sectionMap b) ↔
        Surjective (fderiv ℝ c.sectionMap b)) ∧
      (fderiv ℝ (transportChart (x := x) (y := y) ψ e Φ c).sectionMap b).index =
        (fderiv ℝ c.sectionMap b).index :=
  ⟨Iff.rfl, Iff.rfl, rfl⟩

variable {E' H' M' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [MetricSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {form' : SmoothTwoForm I' M'}
  {A'' : StripData form'} {L₀'' L₁'' : Set M'}
  {x'' y'' : HamiltonianChord A'' L₀'' L₁''}

/-- The continuous linear equivalence on `Lᵖ(openStrip)` induced by `Lm : E ≃L[ℝ] E'`, whose
forward map is definitionally `(Lm : E →L[ℝ] E').compLpL p μS`. -/
private def compLpEquiv (Lm : E ≃L[ℝ] E') (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp E p μS ≃L[ℝ] Lp E' p μS :=
  ContinuousLinearEquiv.equivOfInverse
    ((Lm : E →L[ℝ] E').compLpL p μS)
    ((Lm.symm : E' →L[ℝ] E).compLpL p μS)
    (fun y ↦ by
      apply Lp.ext
      filter_upwards [(Lm.symm : E' →L[ℝ] E).coeFn_compLpL ((Lm : E →L[ℝ] E').compLpL p μS y),
        (Lm : E →L[ℝ] E').coeFn_compLpL y] with z h₁ h₂
      rw [h₁, h₂]; exact Lm.symm_apply_apply _)
    (fun y ↦ by
      apply Lp.ext
      filter_upwards [(Lm : E →L[ℝ] E').coeFn_compLpL ((Lm.symm : E' →L[ℝ] E).compLpL p μS y),
        (Lm.symm : E' →L[ℝ] E).coeFn_compLpL y] with z h₁ h₂
      rw [h₁, h₂]; exact Lm.apply_symm_apply _)

/-- `modelChangeChart` conjugates the linearization at a differentiable point `b` by the two
continuous linear equivalences `compLpEquiv Lm p` and `(modelChangeW Lm c).symm`,
preserving `IsFredholm`, `Surjective`, and the exact integer Fredholm index. -/
theorem modelChangeChart_index_eq [CompleteSpace E] [CompleteSpace E']
    (ψ' : ℝ → M → M') (e' : ∀ (t : ℝ) (z : M), TangentSpace I z ≃L[ℝ] TangentSpace I' (ψ' t z))
    (Φ' : C(Square, M) → C(Square, M')) (Lm : E ≃ₗᵢ[ℝ] E')
    (c : StripSectionChart A' x' y' p δ) (b : StripW1p δ c.planes p)
    (hdiff : DifferentiableAt ℝ c.sectionMap b) :
    let T := modelChangeW Lm c
    let c' := modelChangeChart (x := x'') (y := y'') ψ' e' Φ' Lm c
    ((fderiv ℝ c'.sectionMap (T b)).IsFredholm ↔ (fderiv ℝ c.sectionMap b).IsFredholm) ∧
      (Surjective (fderiv ℝ c'.sectionMap (T b)) ↔ Surjective (fderiv ℝ c.sectionMap b)) ∧
      (fderiv ℝ c'.sectionMap (T b)).index = (fderiv ℝ c.sectionMap b).index := by
  intro T c'
  let S := compLpEquiv Lm.toContinuousLinearEquiv p
  have hTb : T.symm (T b) = b := T.symm_apply_apply b
  have hderiv : HasFDerivAt c'.sectionMap
      (S.toContinuousLinearMap.comp
        ((fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap)) (T b) := by
    have hinner : HasFDerivAt (fun b' ↦ c.sectionMap (T.symm b'))
        ((fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap) (T b) := by
      have hd : HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) (T.symm (T b)) := by
        rw [hTb]; exact hdiff.hasFDerivAt
      exact hd.comp (T b) T.symm.hasFDerivAt
    exact S.hasFDerivAt.comp (T b) hinner
  rw [hderiv.fderiv]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have h1 : S.symm.toContinuousLinearMap.comp
          (S.toContinuousLinearMap.comp
            ((fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap)) =
          (fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap :=
        ContinuousLinearMap.ext fun z ↦ S.symm_apply_apply _
      have h2 : ((fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap).comp
          T.toContinuousLinearMap = fderiv ℝ c.sectionMap b :=
        ContinuousLinearMap.ext fun z ↦ congrArg (fderiv ℝ c.sectionMap b) (T.symm_apply_apply z)
      have hf1 : ((fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap).IsFredholm :=
        h1 ▸ S.symm.isFredholm.comp h
      exact h2 ▸ hf1.comp T.isFredholm
    · intro h
      exact S.isFredholm.comp (h.comp T.symm.isFredholm)
  · constructor
    · intro h y
      obtain ⟨z, hz⟩ := h (S y)
      exact ⟨T.symm z, S.injective hz⟩
    · intro h
      exact S.surjective.comp (h.comp T.symm.surjective)
  · calc
      (S.toContinuousLinearMap.comp
          ((fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap)).index
          = ((fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap).index :=
        ((fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap).index_equiv_comp S
      _ = (fderiv ℝ c.sectionMap b).index :=
        (fderiv ℝ c.sectionMap b).index_comp_equiv T.symm

/-- **`(D) = (E)` concrete end-frame transport preserves Fredholmness, surjectivity, and integer
index:** given any realized `StripSectionChart` `c` of a physical end strip `w` of `P` on
`Dart E → S²` at a core point `b₀` (with weight `δ`), the two-step transport (forward flow
`chordFlow P t 1` to `chordFinalFrameData`, then selected-edge coordinate map `coordinates edge`
to `compactData`) produces a realized chart `c'` of `v` with the **exact same** `IsFredholm`,
`Surjective`, and integer `index`. -/
theorem endFrameTransport_preserves_index
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (P : StripData (sphereProductForm (Dart E))) (i : Finset E × Bool)
    {x y : HamiltonianChord P G.vertexConstraint
      (nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge i)}
    (w : Strip P x y)
    (k₀ : SmoothEmbedding (nativeVertexModel V) (compactModel edge) ∞
      (V → TrineLevel) (Compact edge))
    (hk₀ : ∀ n, k₀ n = coordinates edge (chordFlow P 0 1 (vertexBraneParam G φ n)))
    {x' y' : HamiltonianChord (compactData edge (chordFinalFrameData P
        (sphereProductForm_isSymplectic (Dart E))))
      (range k₀) (range (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) i))}
    (v : Strip (compactData edge (chordFinalFrameData P
        (sphereProductForm_isSymplectic (Dart E)))) x' y')
    (hvw : ∀ q, v.map q = coordinates edge (chordFlow P q.2.val 1 (w.map q)))
    {δ : ℝ} (c : StripSectionChart P x y 4 δ)
    (hc : c.SectionRealized P x y
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex)
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i))
    (b₀ : StripW1p δ c.planes 4) (hb₀ : b₀ ∈ c.core)
    (hmap : c.map b₀ = w.map) (hzero : c.sectionMap b₀ = 0) :
    ∃ (c' : StripSectionChart (compactData edge (chordFinalFrameData P
          (sphereProductForm_isSymplectic (Dart E)))) x' y' 4 δ)
      (b' : StripW1p δ c'.planes 4),
      c'.SectionRealized (compactData edge (chordFinalFrameData P
          (sphereProductForm_isSymplectic (Dart E)))) x' y'
        (cobordismFixedBoundary_embeddingBrane k₀)
        (cobordismFixedBoundary_embeddingBrane
          (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) i)) ∧
      b' ∈ c'.core ∧ c'.map b' = v.map ∧ c'.sectionMap b' = 0 ∧
      ((fderiv ℝ c'.sectionMap b').IsFredholm ↔ (fderiv ℝ c.sectionMap b₀).IsFredholm) ∧
      (Surjective (fderiv ℝ c'.sectionMap b') ↔ Surjective (fderiv ℝ c.sectionMap b₀)) ∧
      (fderiv ℝ c'.sectionMap b').index = (fderiv ℝ c.sectionMap b₀).index := by
  let hσF := sphereProductForm_isSymplectic (Dart E)
  let B₀ := graphBranes G φ JainFirst.Floer.V2.Label.vertex
  let Bend := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i
  let v₁ := chordFinalFrameStrip hσF w
  have hb (n : V → TrineLevel) :
      MDifferentiableAt B₀.model (sphereProductModel (Dart E)) B₀.embedding n :=
    ((graphBranes_embedded G φ JainFirst.Floer.V2.Label.vertex).1 n).mdifferentiableAt (by simp)
  have hsupp : B₀.support = G.vertexConstraint := range_vertexBraneParam G φ
  obtain ⟨Kf, hKf, hfnorm⟩ := chordFrameNormBound_of_sphereProduct P
  have hlow' (z : Dart E → UnitSphere) (u : TangentSpace (sphereProductModel (Dart E)) z) :
      B₀.TangentAt z u ↔ (movedBrane B₀ (chordFlow P 0 1)).TangentAt (chordFlow P 0 1 z)
        (chordToFinalTransport P hσF.isNondegenerate 0 z u) := by
    let Tf := chordFinalFrameTransport P hσF.isNondegenerate (chordFlow P 0 1 z) 0
    refine ((movedBrane_chordFlow_tangentAt_iff P hσF B₀ hb _ _).trans
      (braneData_tangentAt_congr B₀ ?_ ?_)).symm
    · exact (chordFlow_trans P hσF.isNondegenerate 0 1 0 z).trans (chordFlow_self P 0 z)
    · exact Tf.apply_symm_apply u
  have hup' (z : Dart E → UnitSphere) (u : TangentSpace (sphereProductModel (Dart E)) z) :
      Bend.TangentAt z u ↔ Bend.TangentAt (chordFlow P 1 1 z)
        (chordToFinalTransport P hσF.isNondegenerate 1 z u) :=
    braneData_tangentAt_congr Bend (chordFlow_self P 1 z).symm
      (chordToFinalTransport_one P hσF.isNondegenerate z u).symm
  let c₁ := transportChart
      (x := chordFinalFrameChord P hσF x) (y := chordFinalFrameChord P hσF y)
      (fun t ↦ chordFlow P t 1)
      (fun t z ↦ chordToFinalTransport P hσF.isNondegenerate t z)
      (chordToFinalMap P hσF.isNondegenerate) c
  have hc₁ : c₁.SectionRealized (chordFinalFrameData P hσF)
      (chordFinalFrameChord P hσF x) (chordFinalFrameChord P hσF y)
      (movedBrane B₀ (chordFlow P 0 1)) Bend :=
    transportChart_sectionRealized
      (x := chordFinalFrameChord P hσF x) (y := chordFinalFrameChord P hσF y)
      (fun t ↦ chordFlow P t 1)
      (fun t z ↦ chordToFinalTransport P hσF.isNondegenerate t z)
      (chordToFinalMap P hσF.isNondegenerate)
      (movedBrane B₀ (chordFlow P 0 1)) Bend B₀ Bend
      (contMDiff_chordFlow_toOne P hσF.isNondegenerate)
      (fun t ↦ chordFlow_injective P hσF.isNondegenerate t 1)
      (fun t z u ↦ chordToFinalTransport_apply P hσF.isNondegenerate t z u)
      (fun m u hu ↦ stripMap_chordToFinalMap P hσF.isNondegenerate m hu)
      (fun m hm u hu ↦ chordToFinalMap_stripResidual P hσF m hm hu)
      hlow' hup' hKf (chordToFinalTransport_normBound P hσF hfnorm)
      ((movedBrane_support B₀ _).trans (by rw [hsupp]))
      ((nativeTraceEndStageBrane_support hR (Fact.out (p := R < 1 / 8)) edge i).trans
        (nativeTraceEndUpperSupport_eq_range hR (Fact.out (p := R < 1 / 8)) edge i).symm) c hc
  have hhv : coordinatesMap edge v₁.map = v.map :=
    ContinuousMap.ext fun q ↦ (hvw q).symm
  have hres : ∀ m : C(Square, Dart E → UnitSphere),
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) ∞ (stripMap m) Floer.closedStrip →
      ∀ w' ∈ openStrip,
        (stripResidual (compactData edge (chordFinalFrameData P hσF))
          (coordinatesMap edge m) w' :
            (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
              (RemainingDart edge → EuclideanSpace ℝ (Fin 2))) =
          coordinateTangentEquiv edge (stripMap m w')
            (stripResidual (chordFinalFrameData P hσF) m w') :=
    fun m hm w' hw' ↦
      compactData_stripResidual edge (chordFinalFrameData P hσF) (fun _ _ ↦ rfl) m hm hw'
  have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (z : Dart E → UnitSphere)
      (u : TangentSpace (sphereProductModel (Dart E)) z),
      ‖tangentSpaceCastModel (compactModel edge) (coordinates edge z)
          (coordinateTangentEquiv edge z u)‖ ≤
          1 * ‖tangentSpaceCastModel (sphereProductModel (Dart E)) z u‖ ∧
        ‖tangentSpaceCastModel (sphereProductModel (Dart E)) z u‖ ≤
          1 * ‖tangentSpaceCastModel (compactModel edge) (coordinates edge z)
            (coordinateTangentEquiv edge z u)‖ := by
    intro _ _ z u
    have h : ‖tangentSpaceCastModel (compactModel edge) (coordinates edge z)
        (coordinateTangentEquiv edge z u)‖ =
        ‖tangentSpaceCastModel (sphereProductModel (Dart E)) z u‖ :=
      (coordinateModelIsometry edge).norm_map u
    rw [h, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  let Lm := coordinateModelIsometry edge
  let T := modelChangeW Lm c₁
  let c₂ := modelChangeChart (x := x') (y := y')
      (fun _ ↦ coordinates edge) (fun _ z ↦ coordinateTangentEquiv edge z)
      (coordinatesMap edge) Lm c₁
  have hc₂ := modelChangeChart_sectionRealized (x := x') (y := y')
      (fun _ ↦ coordinates edge) (fun _ z ↦ coordinateTangentEquiv edge z)
      (coordinatesMap edge) Lm
      (cobordismFixedBoundary_embeddingBrane k₀)
      (cobordismFixedBoundary_embeddingBrane
        (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) i))
      (movedBrane B₀ (chordFlow P 0 1)) Bend
      ((contMDiff_coordinates edge).comp contMDiff_snd) (fun _ ↦ injective_coordinates edge)
      (fun _ z u ↦ coordinateTangentEquiv_apply edge z u) (fun _ _ _ ↦ rfl) hres
      (movedVertexBrane_tangentAt_iff_compact G φ edge P k₀ hk₀)
      (endStageBrane_tangentAt_iff_compact edge hR i) one_pos hnorm rfl rfl c₁ hc₁
  have hdiff : DifferentiableAt ℝ c.sectionMap b₀ :=
    ((hc.2.2.2.2.2.2.2.1 b₀ (hc.2.2.2.2.2.1 hb₀)).contDiffAt
      (hc.2.2.2.2.1.mem_nhds (hc.2.2.2.2.2.1 hb₀))).differentiableAt (by simp)
  have hidx := modelChangeChart_index_eq (x'' := x') (y'' := y')
      (fun _ ↦ coordinates edge) (fun _ z ↦ coordinateTangentEquiv edge z)
      (coordinatesMap edge) Lm c₁ b₀ hdiff
  have hTb : T.symm (T b₀) = b₀ := T.symm_apply_apply b₀
  refine ⟨c₂, T b₀, hc₂, ?_, ?_, ?_, hidx.1, hidx.2.1, hidx.2.2⟩
  · change T.symm (T b₀) ∈ c₁.core; rw [hTb]; exact hb₀
  · change coordinatesMap edge (chordToFinalMap P hσF.isNondegenerate (c.map (T.symm (T b₀)))) =
      v.map
    rw [hTb, hmap]; exact hhv
  · change (Lm.toContinuousLinearEquiv.toContinuousLinearMap).compLpL 4 μS
        (c.sectionMap (T.symm (T b₀))) = 0
    rw [hTb, hzero, map_zero]

end ChartIndexInvariance

/-! ## Section 2: `(A) = (B)` — Zero-weight frame independence & feature lifting -/

section ZeroWeightIndependence

variable (D : Type) [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Vₑ" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Vₖ" => ((R² × R²) × (D → R²))
local notation "Wₑ" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Wₖ" => ((Vec3 × Vec3) × (D → Vec3))
local notation "Tgt" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Cpt" => ((UnitSphere × UnitSphere) × (D → UnitSphere))
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2))
  (sphereProductModel D))
local notation "iM" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "iK" => cobordismFixedBoundary_compactProductInclusion D
local notation "nativeForm" => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint

/-- Insert zero in the planar ambient coordinate. -/
private def ambientLift : Wₖ →L[ℝ] Wₑ :=
  ((ContinuousLinearMap.inr ℝ ℂ (Vec3 × Vec3)).comp
    (ContinuousLinearMap.fst ℝ (Vec3 × Vec3) (D → Vec3))).prod
    (ContinuousLinearMap.snd ℝ (Vec3 × Vec3) (D → Vec3))

/-- Forget the planar model coordinate. -/
private def modelProj : Vₑ →L[ℝ] Vₖ :=
  ((ContinuousLinearMap.snd ℝ ℂ (R² × R²)).comp
    (ContinuousLinearMap.fst ℝ (ℂ × (R² × R²)) (D → R²))).prod
    (ContinuousLinearMap.snd ℝ (ℂ × (R² × R²)) (D → R²))

/-- Lift a compact ambient matrix by inserting `0` on the planar factor. -/
private def matrixLift : (Vₖ →L[ℝ] Wₖ) →L[ℝ] (Vₑ →L[ℝ] Wₑ) :=
  ((ContinuousLinearMap.compL ℝ Vₑ Vₖ Wₑ).flip (modelProj D)).comp
    (ContinuousLinearMap.compL ℝ Vₖ Wₖ Wₑ (ambientLift D))

/-- Constant planar-identity ambient matrix `((z, _), _) ↦ ((z, 0), 0)`. -/
private def planarIdMatrix : Vₑ →L[ℝ] Wₑ :=
  ((ContinuousLinearMap.inl ℝ ℂ (Vec3 × Vec3)).comp
    ((ContinuousLinearMap.fst ℝ ℂ (R² × R²)).comp
      (ContinuousLinearMap.fst ℝ (ℂ × (R² × R²)) (D → R²)))).prod 0

/-- Linear lift of compact physical features `(time, point, matrix)`. -/
private def featureLift :
    CobordismFixedBoundaryFeatures Vₖ Wₖ →L[ℝ] CobordismFixedBoundaryFeatures Vₑ Wₑ :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((ambientLift D).prodMap (matrixLift D))

private theorem fullFeatures_eq_lift (c : ℂ) (v : C(Square, Cpt)) (u : C(Square, Tgt))
    (huv : u = NativeCylindricalDiagonal.Fibre.insertMap c v)
    (F : CobordismFixedBoundaryAmbientFrame iM u)
    (K : CobordismFixedBoundaryAmbientFrame iK v)
    (hMK : ∀ q x, F.matrix q x =
      ((x.1.1, (K.matrix q (x.1.2, x.2)).1), (K.matrix q (x.1.2, x.2)).2)) :
    cobordismFixedBoundary_physicalFeatures iM u F.matrix =
      fun z ↦ ((0 : ℝ), (((c, (0 : Vec3 × Vec3)), (0 : D → Vec3)) : Wₑ), planarIdMatrix D) +
        featureLift D (cobordismFixedBoundary_physicalFeatures iK v K.matrix z) := by
  subst huv
  funext z
  let q : Square := (stripParameter z.1, chordParameter z.2)
  have hm : F.matrix q = planarIdMatrix D + matrixLift D (K.matrix q) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hMK]
    exact Prod.ext (Prod.ext (add_zero _).symm (zero_add _).symm) (zero_add _).symm
  have hp : iM (NativeCylindricalDiagonal.Fibre.insertMap c v q) =
      ((c, (0 : Vec3 × Vec3)), (0 : D → Vec3)) + ambientLift D (iK (v q)) := by
    simp only [cobordismFixedBoundary_fullAmbientInclusion,
      cobordismFixedBoundary_compactProductInclusion, cobordismFixedBoundary_prodAmbient,
      SmoothEmbedding.coe_ofIsSmoothEmbedding, ambientLift,
      NativeCylindricalDiagonal.Fibre.insertMap,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
    rfl
  change ((chordParameter z.2).val, iM (NativeCylindricalDiagonal.Fibre.insertMap c v q),
      F.matrix q) =
    ((0 : ℝ) + (chordParameter z.2).val,
      ((c, (0 : Vec3 × Vec3)), (0 : D → Vec3)) + ambientLift D (iK (v q)),
      planarIdMatrix D + matrixLift D (K.matrix q))
  rw [zero_add, hp, hm]

private theorem full_uniqueDiffOn : UniqueDiffOn ℝ Floer.closedStrip := by
  have he : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    Set.ext fun z ↦ by simp [Floer.closedStrip]
  rw [he]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

/-- Reverse of `Compact.compactFeatures_bound`: a bound on the first spatial derivative of the
compact physical features of `(v, K)` bounds the first spatial derivative of the cylindrical
physical features of `(insertMap c v, F)` whenever `F.matrix = id ⊕ K.matrix`. -/
theorem fullFeatures_bound_of_compact (c : ℂ) (v : C(Square, Cpt))
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) IK ∞ (stripMap v) Floer.closedStrip)
    (u : C(Square, Tgt)) (huv : u = NativeCylindricalDiagonal.Fibre.insertMap c v)
    (F : CobordismFixedBoundaryAmbientFrame iM u)
    (K : CobordismFixedBoundaryAmbientFrame iK v)
    (hMK : ∀ q x, F.matrix q x =
      ((x.1.1, (K.matrix q (x.1.2, x.2)).1), (K.matrix q (x.1.2, x.2)).2))
    {B : ℝ} (hB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures iK v K.matrix)
        Floer.closedStrip z‖ ≤ B) :
    ∃ B' : ℝ, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures iM u F.matrix)
        Floer.closedStrip z‖ ≤ B' := by
  refine ⟨‖featureLift D‖ * B, fun z hz ↦ ?_⟩
  have hf := (contDiffOn_cobordismFixedBoundary_physicalFeatures iK v K hv).differentiableOn
    (by simp) z hz
  have hcomp := (featureLift D).hasFDerivAt.comp_hasFDerivWithinAt z hf.hasFDerivWithinAt
  have hconst : HasFDerivWithinAt
      (fun _ : ℝ × ℝ ↦ ((0 : ℝ), (((c, (0 : Vec3 × Vec3)), (0 : D → Vec3)) : Wₑ),
        planarIdMatrix D)) (0 : (ℝ × ℝ) →L[ℝ] CobordismFixedBoundaryFeatures Vₑ Wₑ)
      Floer.closedStrip z :=
    hasFDerivWithinAt_const _ _ _
  have hsum := hconst.add hcomp
  rw [zero_add] at hsum
  have hd := hsum.fderivWithin (full_uniqueDiffOn z hz)
  rw [fullFeatures_eq_lift D c v u huv F K hMK]
  change ‖fderivWithin ℝ
      ((fun _ : ℝ × ℝ ↦ ((0 : ℝ), (((c, (0 : Vec3 × Vec3)), (0 : D → Vec3)) : Wₑ),
          planarIdMatrix D)) +
        ⇑(featureLift D) ∘ cobordismFixedBoundary_physicalFeatures iK v K.matrix)
      Floer.closedStrip z‖ ≤ ‖featureLift D‖ * B
  rw [hd]
  exact ((featureLift D).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (hB z hz) (norm_nonneg _))

end ZeroWeightIndependence

section ZeroWeightFrame

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "hω" D:max => (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
  (sphereProductForm_isSymplectic D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint

/-- **`(A) = (B)` — Zero-weight frame independence on a single strip:**
any two zero-weight spatial sections `U, V` on the **same** actual strip `u` whose ambient
frames `F, G` both carry `MixedStageCobordismRelativeNativeRoundProfile` have the **exact same
integer Fredholm index** (via `mixedStageCobordismRelativeActualZeroWeightDifference_eq_disc`
at `v = u`). -/
theorem zeroWeight_frame_index_eq
    {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
    [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
    {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
    (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower profile P)
    (hj₁ : range j₁ = cobordismFixedBoundaryUpper hR rest)
    (C : MixedStageCobordismRelativeSections D
      (stripLabels (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)))
    (hC₀ : ∀ x (hx : j₀ x ∈ cobordismFixedBoundaryLower profile P),
      C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
    (hC₁ : ∀ x (hx : j₁ x ∈ cobordismFixedBoundaryUpper hR rest),
      C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    {A : StripData (nativeForm D)} (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip A input output)
    (F G : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u.map)
    (hU₀ : ∀ s, u.map (s, chordStart) ∈ range j₀)
    (hU₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)
    {T₀ : CobordismFixedBoundaryCompactTube (cobordismFixedBoundary_fullAmbientInclusion D)
      j₀ j₁ u.map F.matrix}
    {T₁ : CobordismFixedBoundaryCompactTube (cobordismFixedBoundary_fullAmbientInclusion D)
      j₀ j₁ u.map G.matrix}
    (U : CobordismFixedBoundarySpatialSectionData A T₀ 0
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame hU₀ hU₁))
    (V : CobordismFixedBoundarySpatialSectionData A T₁ 0
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map G.frame hU₀ hU₁))
    (PF : MixedStageCobordismRelativeNativeRoundProfile D F)
    (PG : MixedStageCobordismRelativeNativeRoundProfile D G) :
    U.linearization.index = V.linearization.index := by
  let g (b : Bool) := if b then input else output
  have hMid (b : Bool) : u.map (side b, mid) = (g b).val chordStart := by
    cases b
    · exact (u.atOutput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero output mid)
    · exact (u.atInput mid).trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero input mid)
  have hp₀Ex (b : Bool) : ∃ p, j₀ p = (g b).val chordStart :=
    Set.mem_range.mp (mixedStageCobordismRelative_mem_range_of_eq (j₀ : N₀ → Xₘ D) hj₀
      (g b).property.1)
  have hp₁Ex (b : Bool) : ∃ p, j₁ p = (g b).val chordStart := by
    obtain ⟨q, hq⟩ := Set.mem_range.mp
      (mixedStageCobordismRelative_mem_range_of_eq (j₁ : N₁ → Xₘ D) hj₁ (g b).property.2.1)
    exact ⟨q, hq.trans (Native.Gluing.chord_constant_of_zeroHamiltonian A hZero (g b) chordFinish)⟩
  choose p₀ hp₀ using hp₀Ex
  choose p₁ hp₁ using hp₁Ex
  have hRead := mixedStageCobordismRelativeActualZeroWeightDifference_eq_disc D j₀ j₁ hR profile P
    rest hj₀ hj₁ C hC₀ hC₁ u u F G hU₀ hU₁ hU₀ hU₁ U V PF PG hZero (hω D).isNondegenerate hL₀ hL₁
    p₀ p₁ (fun b ↦ (hp₀ b).trans (hMid b).symm) (fun b ↦ (hp₁ b).trans (hMid b).symm)
    (fun b ↦ (hTrans (g b) (p₀ b) (p₁ b) (hp₀ b) (hp₁ b)).disjoint)
  have hdiff0 : mixedStageCobordismClosedStripDifference hR profile P rest u u = 0 :=
    Subtype.ext ((mixedStageCobordismClosedStripDifference_val hR profile P rest u u).trans
      (sub_self u.polygonClass))
  exact sub_eq_zero.mp (hRead.1.trans ((congrArg C.maslov hdiff0).trans (map_zero C.maslov)))

/-- `zeroWeight_frame_index_eq` specialized to `U = (selection u).reference`. -/
theorem levelIndex_eq_zeroWeight_section_index
    {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
    [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
    [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
    [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
    [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
    (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
    {R : ℝ} (hR : 0 < R) (profile : ℝ → ℝ)
    (P : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (rest : Set (D → UnitSphere))
    (hj₀ : range j₀ = cobordismFixedBoundaryLower profile P)
    (hj₁ : range j₁ = cobordismFixedBoundaryUpper hR rest)
    (C : MixedStageCobordismRelativeSections D
      (stripLabels (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)))
    (hC₀ : ∀ x (hx : j₀ x ∈ cobordismFixedBoundaryLower profile P),
      C.plane false ⟨j₀ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
    (hC₁ : ∀ x (hx : j₁ x ∈ cobordismFixedBoundaryUpper hR rest),
      C.plane true ⟨j₁ x, hx⟩ = mixedStageCobordismRelativeEmbeddedTangent D j₁ x)
    {A : StripData (nativeForm D)} (hZero : ∀ t x, A.hamiltonian (t, x) = 0)
    (hL₀ : (hω D).isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : (hω D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hTrans : ∀ (g : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
        (cobordismFixedBoundaryUpper hR rest)) (p₀ : N₀) (p₁ : N₁),
      j₀ p₀ = g.val chordStart → j₁ p₁ = g.val chordStart →
      IsCompl (mfderiv I₀ (Iₘ D) j₀ p₀).range (mfderiv I₁ (Iₘ D) j₁ p₁).range)
    {r η : ℝ} (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hj₀ hj₁ A r η)
    {input output : HamiltonianChord A (cobordismFixedBoundaryLower profile P)
      (cobordismFixedBoundaryUpper hR rest)}
    (u : Strip A input output)
    (G : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u.map)
    (hU₀ : ∀ s, u.map (s, chordStart) ∈ range j₀)
    (hU₁ : ∀ s, u.map (s, chordFinish) ∈ range j₁)
    {T₁ : CobordismFixedBoundaryCompactTube (cobordismFixedBoundary_fullAmbientInclusion D)
      j₀ j₁ u.map G.matrix}
    (V : CobordismFixedBoundarySpatialSectionData A T₁ 0
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u.map G.frame hU₀ hU₁))
    (PG : MixedStageCobordismRelativeNativeRoundProfile D G) :
    levelIndex D j₀ j₁ hj₀ hj₁ selection u = V.linearization.index :=
  zeroWeight_frame_index_eq D j₀ j₁ hR profile P rest hj₀ hj₁ C hC₀ hC₁ hZero hL₀ hL₁ hTrans u
    (selection u).frame G _ _ (selection u).reference V (selection u).profile PG

end ZeroWeightFrame


end JainFirst.Unconditional.CylindricalEndBlocks
