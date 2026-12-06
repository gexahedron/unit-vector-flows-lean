module

public import JainFirst.Unconditional.CylindricalEndBlocks.Carriers
public import JainFirst.Unconditional.CrossBlock.Energy.RetainedMemberSelectedRigidFiniteness
public import JainFirst.Unconditional.CrossBlock.Energy.LowerFactor
public import JainFirst.Unconditional.CrossBlock.Energy.UpperFactor
public import JainFirst.Unconditional.CrossBlock.Energy.UpperSliceGeneration
public import JainFirst.Pairwise.NativeCylindricalFactorContracts
public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
import all JainFirst.Native.BlockC2RelativeNaturality
import all TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import all TauCeti.Topology.Category.TopPair
import all Mathlib.Topology.Category.TopPair

/-!
# Self-loop parity (`input = output`) on retained cylindrical members

Using `regroupedTrineProduct_area_integralPeriod`, `cylindricalTraceRelativeMaslov_even`,
`remainingFactorAreaCharacter_even`, `upperSliceGeneration`, and `pairDiscMonotone_of_factors'`,
every disc Maslov number `C.discMaslov b B` on a retained cylindrical profile is even.
Applying `chainIndex_eq_maslov` to the two-level matched chain `(u, u)` of any self-loop strip
`u : Strip A x x` proves `Even (levelIndex sel u)`, hence `levelIndex sel u ≠ 1` and
`indexOneQuotient ... x x = ∅`. Also records emptiness of the forbidden incoming
`antidiagonal → torus` `indexOneQuotient`.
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
  JainFirst.Pairwise.NativeCylindricalFactor
  JainFirst.Pairwise.NativeCylindricalRigid
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CrossBlock
  JainFirst.Unconditional.CrossBlock.RetainedMember

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 512
set_option quotPrecheck false

local instance endBlocksParityFactFourInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance endBlocksParityVec3FactInst : Fact (Module.finrank ℝ Vec3 = 2 + 1) :=
  ⟨by simp [Vec3]⟩
local instance endBlocksParitySphereManifoldInst : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance endBlocksParityProductManifoldInst {D : Type} [Fintype D] :
    IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "Zₘ" => ModuleCat.of ℤ ℤ

section RetainedSelfParity

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool →
    SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "hωF" => sphereProductForm_isSymplectic (Dart E)
local notation "hSmall" => Fact.out (p := R < 1 / 8)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P₀" => originalHeightData hRef upper hUpper a (∅, false)
local notation "Moved" => originalMovedLower G hRef upper hUpper a
local notation "C₀" => compactSupport edge Moved
local notation "Rest" s:max => remainingStage edge s
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile C₀
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (Rest s)
local notation "kLow" => movedLowerEmbedding G φ edge P₀
local notation "outLow" =>
  lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
local notation "inLow" =>
  lowerEmbedding G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))

local instance endBlocksParityTraceChartInst :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance endBlocksParityTraceManifoldInst :
    IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- `range (movedLowerEmbedding G φ edge P₀) = compactSupport edge Moved`. -/
theorem movedLower_range_eq_C₀ : range kLow = C₀ := by
  rw [originalMovedLower_eq_finalLower G hRef upper hUpper a (∅, false)]
  simpa only [movedLowerEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
    movedLowerParam_range G φ edge P₀

/-- `range (remainingEmbedding edge s) = remainingStage edge s`. -/
private theorem remaining_range_eq_Rest (s : Finset E) :
    range (remainingEmbedding edge s) = Rest s := by
  simpa only [remainingEmbedding, SmoothEmbedding.coe_ofIsSmoothEmbedding] using
    remainingParam_range edge s

/-! ## Section 4: Self-loop parity (`input = output`) and unconditional finiteness -/

/-- Every disc Maslov number `C.discMaslov b B` on a retained profile is even (combining
`regroupedTrineProduct_area_integralPeriod`, `cylindricalTraceRelativeMaslov_even`,
`remainingFactorAreaCharacter_even`, `upperSliceGeneration`, and `pairDiscMonotone_of_factors'`). -/
theorem retainedData_discMaslov_even (s : Finset E)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (C : MixedStageCobordismRelativeSections RD
      (stripLabels (cobordismFixedBoundaryLower profile (range kLow))
        (cobordismFixedBoundaryUpper hR (range (remainingEmbedding edge s)))))
    (hC₀ : ∀ x (hx : lowerEmbedding G φ edge P₀ hprofile x ∈
        cobordismFixedBoundaryLower profile (range kLow)),
      C.plane false ⟨lowerEmbedding G φ edge P₀ hprofile x, hx⟩ =
        mixedStageCobordismRelativeEmbeddedTangent RD (lowerEmbedding G φ edge P₀ hprofile) x)
    (hC₁ : ∀ x (hx : upperEmbedding edge hR s x ∈
        cobordismFixedBoundaryUpper hR (range (remainingEmbedding edge s))),
      C.plane true ⟨upperEmbedding edge hR s x, hx⟩ =
        mixedStageCobordismRelativeEmbeddedTangent RD (upperEmbedding edge hR s) x)
    (b : Bool)
    (B : DiscClass (M := CobordismFixedBoundaryAmbient (RD → UnitSphere))
      (stripLabels (cobordismFixedBoundaryLower profile (range kLow))
        (cobordismFixedBoundaryUpper hR (range (remainingEmbedding edge s))) b)) :
    Even (C.discMaslov b B) := by
  let j₀ := lowerEmbedding G φ edge P₀ hprofile
  let j₁ := upperEmbedding edge hR s
  let hj₀ : range j₀ = cobordismFixedBoundaryLower profile (range kLow) :=
    cobordismFixedBoundaryLowerEmbedding_range hprofile kLow
  let hj₁ : range j₁ = cobordismFixedBoundaryUpper hR (range (remainingEmbedding edge s)) :=
    cobordismFixedBoundaryUpperEmbedding_range hR (remainingEmbedding edge s)
  have hL₀ := lowerEmbedding_isLagrangian G φ edge P₀ hprofile
  have hL₁ := upperEmbedding_isLagrangian edge hR s
  have hMono := pairDiscMonotone_of_factors' RD j₀ j₁ hR hSmall hprofile
    kLow (movedLowerEmbedding_range_isClosed G φ edge P₀)
    (movedLowerEmbedding_isLagrangianMap G φ edge P₀)
    (remainingEmbedding edge s) (remainingEmbedding_range_isClosed edge s)
    (remainingEmbedding_isLagrangianMap edge s) (remainingEmbedding_range_nonempty edge s)
    hj₀ hj₁ C hC₀ hC₁ hL₀ hL₁
    (movedLower_existingFactorMaslovArea G φ edge P₀)
    (remaining_existingFactorMaslovArea G φ edge s)
  have even_of_two_pi : ∀ {m : ℤ} {val : ℝ},
      val = Real.pi * (m : ℝ) → (∃ k : ℤ, val = 2 * Real.pi * (k : ℝ)) → Even m := by
    rintro m val hm ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hEq : (m : ℝ) = ((k + k : ℤ) : ℝ) := by
      have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
      apply mul_left_cancel₀ hπ
      push_cast
      linarith
    exact_mod_cast hEq
  cases b
  · -- Lower label `false`: reduce to `factorArea` of `movedLowerEmbedding`
    let L₀' := cobordismFixedBoundaryLower profile (range kLow)
    let L₁' := cobordismFixedBoundaryUpper hR (range (remainingEmbedding edge s))
    let ιp := mixedStageCobordismLowerInclusionPair profile (range kLow)
    let πp := mixedStageCobordismLowerProjectionPair profile (range kLow)
    have h1 : TopPair.singularHomologyMap ιp Zₘ 2 (TopPair.singularHomologyMap πp Zₘ 2 B) = B := by
      rw [← ModuleCat.comp_apply,
        mixedStageCobordismLowerProjectionPair_comp_inclusion_homology profile (range kLow)
          hprofile.continuous 2]
      rfl
    obtain ⟨B', rfl⟩ : ∃ B' : DiscClass (M := Compact edge) (range kLow),
        B = TopPair.singularHomologyMap ιp Zₘ 2 B' := ⟨_, h1.symm⟩
    have hvan := mpullback_eq_zero_of_isLagrangianMap _
      (movedLowerEmbedding_isLagrangianMap G φ edge P₀)
    let ι := lowerInclusionMap RD profile
    have hmem (x : range kLow) : ι x.val ∈ L₀' :=
      mixedStageCobordismLowerInclusion_mapsTo profile (range kLow) x.property
    have harea : pairDiscArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ false
        (TopPair.singularHomologyMap ιp Zₘ 2 B') =
        factorArea (lowerFactorForm RD) (lowerFactorForm_closed RD) kLow hvan B' := by
      let c₀ := pairLabelCharts RD j₀ j₁ hj₀ hj₁ 0
      have := pairLabel_isManifold RD j₀ j₁ hj₀ hj₁ 0
      have := pairLabel_sigmaCompact RD j₀ j₁ hj₀ hj₁ 0
      let cP := factorCharts kLow
      have := factor_isManifold kLow
      have := factor_sigmaCompact kLow
      let gfun : range kLow → nativeTwoLabels L₀' L₁' 0 := fun x ↦ ⟨ι x.val, hmem x⟩
      have hg : ContMDiff IV (pairBrane RD j₀ j₁ 0).model ∞ gfun :=
        (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 0).contMDiff_iff_comp.mpr
          ((contMDiff_lowerInclusionMap RD profile).comp (factor_contMDiff_val kLow))
      have hnat := relativeArea_naturality (factor_contMDiff_val kLow) IsEmbedding.subtypeVal
        (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 0).contMDiff IsEmbedding.subtypeVal
        (contMDiff_lowerInclusionMap RD profile) hg (g := gfun) rfl
        (lowerFactorForm RD) (lowerFactorForm_closed RD) (factor_pullback_zero kLow _ hvan)
        (nativeLiftedCollarForm.prod (sphereProductForm RD)) (nativeForm_closed RD)
        (pairLabel_pullback_zero RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ 0)
        (mpullback_lowerInclusion_nativeForm RD profile)
      have hmap : ιp ≫ TopPair.ofSubsetMap
            (𝟙 (TopCat.of (CobordismFixedBoundaryAmbient (RD → UnitSphere))))
            (stripLabel_mapsTo_nativeTwoLabels RD false) =
          continuousRelativePairMap (factor_contMDiff_val kLow) IsEmbedding.subtypeVal
            (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 0).contMDiff IsEmbedding.subtypeVal
            (contMDiff_lowerInclusionMap RD profile) hg (g := gfun) rfl :=
        TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
      have h2 := ConcreteCategory.congr_hom hnat B'
      rw [ModuleCat.comp_apply, ← hmap, TopPair.singularHomologyMap_comp,
        ModuleCat.comp_apply] at h2
      exact h2
    have hv₀ : mpullback IV (sphereProductModel (Dart E)) (flowedVertexEmbedding G φ P₀)
        (sphereProductForm (Dart E)).val = 0 :=
      mpullback_eq_zero_of_isLagrangianMap (hωF).isNondegenerate
        (chordFlowForward_lagrangianEmbedding P₀ hωF
          (nativeVertexParam_isLagrangianEmbedding G φ) 1).isLagrangianMap
    have hper : ∃ k : ℤ, factorArea (compactForm edge) (compactForm_closed edge) kLow hvan B' =
        2 * Real.pi * (k : ℝ) :=
      regroupedTrineProduct_area_integralPeriod G φ edge (flowedVertexEmbedding G φ P₀) kLow
        (fun _ ↦ rfl) hv₀ hvan B'
    exact even_of_two_pi (hMono false _) (harea.symm ▸ hper)
  · -- Upper label `true`: induct on `upperSliceGeneration`
    have hGen := upperSliceGeneration RD hR hSmall (remainingEmbedding_range_nonempty edge s) B
    induction hGen using AddSubgroup.closure_induction with
    | zero => rw [map_zero]; exact ⟨0, rfl⟩
    | add x y _ _ hx hy => rw [map_add]; exact hx.add hy
    | neg x _ hx => rw [map_neg]; exact hx.neg
    | mem x hx =>
      let L₀' := cobordismFixedBoundaryLower profile (range kLow)
      let L₁' := cobordismFixedBoundaryUpper hR (range (remainingEmbedding edge s))
      rcases hx with hTrace | hRest
      · simp only [mem_iUnion, mem_range] at hTrace
        obtain ⟨q, hq, a', rfl⟩ := hTrace
        let τ := traceSliceMap RD hR (range (remainingEmbedding edge s)) q hq
        let fsl : C(ℂ × (UnitSphere × UnitSphere),
            CobordismFixedBoundaryAmbient (RD → UnitSphere)) :=
          ⟨fun z ↦ (z, q), by fun_prop⟩
        have hf : ContMDiff (ModelWithCorners.prod 𝓘(ℝ, ℂ)
            (ModelWithCorners.prod (𝓡 2) (𝓡 2))) IM ∞ fsl :=
          contMDiff_id.prodMk contMDiff_const
        have hmem (z : cylindricalTrace hR) : fsl z.val ∈ L₁' := ⟨z.property, hq⟩
        have harea : pairDiscArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ true
            (TopPair.singularHomologyMap τ Zₘ 2 a') =
            cylindricalTraceRelativeArea hR hSmall a' := by
          let c₁ := pairLabelCharts RD j₀ j₁ hj₀ hj₁ 1
          have := pairLabel_isManifold RD j₀ j₁ hj₀ hj₁ 1
          have := pairLabel_sigmaCompact RD j₀ j₁ hj₀ hj₁ 1
          have := (isClosed_cylindricalTrace hR (by linarith [hSmall])).sigmaCompactSpace
          let gfun : cylindricalTrace hR → nativeTwoLabels L₀' L₁' 1 :=
            fun z ↦ ⟨fsl z.val, hmem z⟩
          have hg : ContMDiff IT (pairBrane RD j₀ j₁ 1).model ∞ gfun :=
            (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 1).contMDiff_iff_comp.mpr
              (hf.comp (contMDiff_cylindricalTrace_inclusion hR hSmall))
          have hform : mpullback (ModelWithCorners.prod 𝓘(ℝ, ℂ)
              (ModelWithCorners.prod (𝓡 2) (𝓡 2))) IM fsl
              (nativeLiftedCollarForm.prod (sphereProductForm RD)).val =
              nativeLiftedCollarForm.val := by
            change mpullback _ IM
              (fun z : ℂ × (UnitSphere × UnitSphere) ↦ (id z, (fun _ ↦ q) z))
              (nativeLiftedCollarForm.prod (sphereProductForm RD)).val = _
            rw [mpullback_prodMk_twoForm contMDiff_id contMDiff_const, mpullback_id,
              mpullback_const_twoForm', add_zero]
          have hnat := relativeArea_naturality (contMDiff_cylindricalTrace_inclusion hR hSmall)
            IsEmbedding.subtypeVal
            (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 1).contMDiff IsEmbedding.subtypeVal
            hf hg (g := gfun) rfl
            nativeLiftedCollarForm cylindricalTraceAmbientForm_closed
            (cylindricalTrace_pullback_zero hR hSmall)
            (nativeLiftedCollarForm.prod (sphereProductForm RD)) (nativeForm_closed RD)
            (pairLabel_pullback_zero RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ 1) hform
          have hmap : τ ≫ TopPair.ofSubsetMap
                (𝟙 (TopCat.of (CobordismFixedBoundaryAmbient (RD → UnitSphere))))
                (stripLabel_mapsTo_nativeTwoLabels RD true) =
              continuousRelativePairMap (contMDiff_cylindricalTrace_inclusion hR hSmall)
                IsEmbedding.subtypeVal
                (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 1).contMDiff IsEmbedding.subtypeVal
                hf hg (g := gfun) rfl :=
            TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
          have h2 := ConcreteCategory.congr_hom hnat a'
          rw [ModuleCat.comp_apply, ← hmap, TopPair.singularHomologyMap_comp,
            ModuleCat.comp_apply] at h2
          exact h2
        obtain ⟨k, hk⟩ := cylindricalTraceRelativeMaslov_even hR hSmall a'
        refine even_of_two_pi (hMono true _) ⟨k, ?_⟩
        rw [harea, cylindricalTraceRelativeArea_eq_pi_mul_maslov hR hSmall a', hk]
        push_cast; ring
      · simp only [mem_iUnion, mem_range] at hRest
        obtain ⟨t, ht, b', rfl⟩ := hRest
        let ρ := restSliceMap RD hR (range (remainingEmbedding edge s)) t ht
        let fsl : C(RD → UnitSphere, CobordismFixedBoundaryAmbient (RD → UnitSphere)) :=
          ⟨fun z ↦ (t, z), by fun_prop⟩
        have hf : ContMDiff (sphereProductModel RD) IM ∞ fsl :=
          contMDiff_const.prodMk contMDiff_id
        have hmem (z : range (remainingEmbedding edge s)) : fsl z.val ∈ L₁' := ⟨ht, z.property⟩
        have hvan := mpullback_eq_zero_of_isLagrangianMap _
          (remainingEmbedding_isLagrangianMap edge s)
        have harea : pairDiscArea RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ true
            (TopPair.singularHomologyMap ρ Zₘ 2 b') =
            factorArea (sphereProductForm RD) (restFactorForm_closed RD)
              (remainingEmbedding edge s) hvan b' := by
          let c₁ := pairLabelCharts RD j₀ j₁ hj₀ hj₁ 1
          have := pairLabel_isManifold RD j₀ j₁ hj₀ hj₁ 1
          have := pairLabel_sigmaCompact RD j₀ j₁ hj₀ hj₁ 1
          let cQ := factorCharts (remainingEmbedding edge s)
          have := factor_isManifold (remainingEmbedding edge s)
          have := factor_sigmaCompact (remainingEmbedding edge s)
          let gfun : range (remainingEmbedding edge s) → nativeTwoLabels L₀' L₁' 1 :=
            fun z ↦ ⟨fsl z.val, hmem z⟩
          have hg : ContMDiff (nativeStageModel (remainingActive edge s))
              (pairBrane RD j₀ j₁ 1).model ∞ gfun :=
            (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 1).contMDiff_iff_comp.mpr
              (hf.comp (factor_contMDiff_val (remainingEmbedding edge s)))
          have hform : mpullback (sphereProductModel RD) IM fsl
              (nativeLiftedCollarForm.prod (sphereProductForm RD)).val =
              (sphereProductForm RD).val := by
            change mpullback _ IM (fun z : RD → UnitSphere ↦ ((fun _ ↦ t) z, id z))
              (nativeLiftedCollarForm.prod (sphereProductForm RD)).val = _
            rw [mpullback_prodMk_twoForm contMDiff_const contMDiff_id, mpullback_id,
              mpullback_const_twoForm', zero_add]
          have hnat := relativeArea_naturality (factor_contMDiff_val (remainingEmbedding edge s))
            IsEmbedding.subtypeVal
            (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 1).contMDiff IsEmbedding.subtypeVal
            hf hg (g := gfun) rfl
            (sphereProductForm RD) (restFactorForm_closed RD)
            (factor_pullback_zero (remainingEmbedding edge s) _ hvan)
            (nativeLiftedCollarForm.prod (sphereProductForm RD)) (nativeForm_closed RD)
            (pairLabel_pullback_zero RD j₀ j₁ hj₀ hj₁ hL₀ hL₁ 1) hform
          have hmap : ρ ≫ TopPair.ofSubsetMap
                (𝟙 (TopCat.of (CobordismFixedBoundaryAmbient (RD → UnitSphere))))
                (stripLabel_mapsTo_nativeTwoLabels RD true) =
              continuousRelativePairMap (factor_contMDiff_val (remainingEmbedding edge s))
                IsEmbedding.subtypeVal
                (pairLabel_isSmoothEmbedding RD j₀ j₁ hj₀ hj₁ 1).contMDiff IsEmbedding.subtypeVal
                hf hg (g := gfun) rfl :=
            TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)
          have h2 := ConcreteCategory.congr_hom hnat b'
          rw [ModuleCat.comp_apply, ← hmap, TopPair.singularHomologyMap_comp,
            ModuleCat.comp_apply] at h2
          exact h2
        let pt : UnitSphere := equatorBraneParam 1
        obtain ⟨k, hk⟩ := remainingFactorAreaCharacter_even edge s pt b'
        refine even_of_two_pi (hMono true _) ⟨k, ?_⟩
        rw [harea, remaining_factorArea_eq_character edge s pt b', hk]
        push_cast; ring

/-- Every self-loop strip `u : Strip A x x` (`input = output`) on a retained profile has **even**
full native index `levelIndex sel u` (applying `chainIndex_eq_maslov` to the 2-level chain
`(u, u)` and decomposing the closed class via `exists_disc_sum_of_simplyConnected`). -/
theorem retainedData_selfStrip_levelIndex_even (p : HilbertParameters) (s : Finset E)
    (b : HilbertParameters) {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (hTrans : ∀ (x : ℝ × (V → TrineLevel))
      (y : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)),
      lowerEmbedding G φ edge P₀ hprofile x = upperEmbedding edge hR s y →
      IsCompl (mfderiv (𝓘(ℝ).prod IV) IM (lowerEmbedding G φ edge P₀ hprofile) x).range
        (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IM
          (upperEmbedding edge hR s) y).range)
    {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s)
      (retainedData hQ W p s b) r η)
    {x : HamiltonianChord (retainedData hQ W p s b) (L₀ profile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) x x) :
    Even (levelIndex RD (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s) sel u) := by
  obtain ⟨C, hC₀, hC₁⟩ := exists_nativeSections G φ edge hR P₀ hprofile s
  have key : ∀ (P' : Set ((UnitSphere × UnitSphere) × (RD → UnitSphere)))
      (Q' : Set (RD → UnitSphere)) (hP' : range kLow = P')
      (hQ' : range (remainingEmbedding edge s) = Q')
      (hj₀' : range (lowerEmbedding G φ edge P₀ hprofile) =
        cobordismFixedBoundaryLower profile P')
      (hj₁' : range (upperEmbedding edge hR s) = cobordismFixedBoundaryUpper hR Q')
      (sel' : MixedStageCobordismRelativeUniformFamilySelection RD
        (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s) hj₀' hj₁'
        (retainedData hQ W p s b) r η)
      {x' : HamiltonianChord (retainedData hQ W p s b)
        (cobordismFixedBoundaryLower profile P') (cobordismFixedBoundaryUpper hR Q')}
      (u' : Strip (retainedData hQ W p s b) x' x'),
      Even (levelIndex RD (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
        hj₀' hj₁' sel' u') := by
    rintro _ _ rfl rfl hj₀' hj₁' sel' x' u'
    let ch : MatchedChain (retainedData hQ W p s b)
        (cobordismFixedBoundaryLower profile (range kLow))
        (cobordismFixedBoundaryUpper hR (range (remainingEmbedding edge s))) x' x' :=
      { length := 1
        inputs := fun _ ↦ x'
        outputs := fun _ ↦ x'
        level := fun _ ↦ u'
        input_eq := rfl
        output_eq := rfl
        matched := fun _ ↦ rfl }
    have hIdx := chainIndex_eq_maslov RD (lowerEmbedding G φ edge P₀ hprofile)
      (upperEmbedding edge hR s) hR profile (range kLow) (range (remainingEmbedding edge s))
      hj₀' hj₁' C hC₀ hC₁ (retainedData_hamiltonian_zero hQ W s p b)
      (lowerEmbedding_isLagrangian G φ edge P₀ hprofile) (upperEmbedding_isLagrangian edge hR s)
      (fun _ a' b' ha hb ↦ hTrans a' b' (ha.trans hb.symm)) sel' u' ch
    have hNeg : -(levelIndex RD (lowerEmbedding G φ edge P₀ hprofile) (upperEmbedding edge hR s)
        hj₀' hj₁' sel' u') = C.maslov (closedChainClass u' ch) := by
      rw [← hIdx]
      unfold chainIndex
      simp only [ch]
      rw [Fin.sum_univ_two]
      ring
    let _ := cylinderAmbient_simplyConnected RD
    obtain ⟨z, hz⟩ := StripCompactness.exists_disc_sum_of_simplyConnected
      (X := TopCat.of (CobordismFixedBoundaryAmbient (RD → UnitSphere)))
      (stripLabels (cobordismFixedBoundaryLower profile (range kLow))
        (cobordismFixedBoundaryUpper hR (range (remainingEmbedding edge s))))
      (Classical.arbitrary _) false (closedChainClass u' ch).val (closedChainClass u' ch).property
    have hk : closedChainClass u' ch =
        ∑ d : Bool, (⟨PolygonClass.disc (X := TopCat.of _) _ d (z d),
          PolygonClass.boundary_disc (X := TopCat.of _) _ d (z d)⟩ :
            (PolygonClass.boundary (X := TopCat.of _) _).ker) := by
      apply Subtype.ext; rw [hz]; simp
    have hmas : C.maslov (closedChainClass u' ch) = ∑ d : Bool, C.discMaslov d (z d) := by
      rw [hk, map_sum]
      exact Finset.sum_congr rfl fun d _ ↦ C.maslov_disc d (z d)
    have hEvenNeg : Even (-(levelIndex RD (lowerEmbedding G φ edge P₀ hprofile)
        (upperEmbedding edge hR s) hj₀' hj₁' sel' u')) := by
      rw [hNeg, hmas, Fintype.sum_bool]
      exact (retainedData_discMaslov_even s hprofile C hC₀ hC₁ true (z true)).add
        (retainedData_discMaslov_even s hprofile C hC₀ hC₁ false (z false))
    exact even_neg.mp hEvenNeg
  exact key C₀ (Rest s) movedLower_range_eq_C₀ (remaining_range_eq_Rest s)
    (lowerEmbedding_range G φ edge P₀ hprofile) (upperEmbedding_range edge hR s) sel u

/-- For every outgoing self-pair `(x, x)`, `indexOneQuotient` is empty (`Even n → n ≠ 1`). -/
theorem retainedData_outgoing_indexOneQuotient_self_eq_empty
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection RD outLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (x : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).outgoingProfile) (L₁ s)) :
    indexOneQuotient RD outLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)))
      (upperEmbedding_range edge hR s) sel x x = ∅ := by
  ext q
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨u, -, h1, -⟩
  have hev := retainedData_selfStrip_levelIndex_even hQ W p s b
    (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1))
    (fun a' b' hab ↦ retained_outgoing_tangent_isCompl G φ edge hR WB hRef upper hUpper a
      (retained_seed_endpoints hQ) s a' b' hab) sel u
  rw [h1] at hev
  exact Int.not_even_one hev

/-- For every incoming self-pair `(x, x)` (`edge ∉ s`), `indexOneQuotient` is empty. -/
theorem retainedData_incoming_indexOneQuotient_self_eq_empty
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection RD inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (x : HamiltonianChord (retainedData hQ W p s b) (L₀ (WB).incomingProfile) (L₁ s)) :
    indexOneQuotient RD inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) sel x x = ∅ := by
  ext q
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨u, -, h1, -⟩
  have hev := retainedData_selfStrip_levelIndex_even hQ W p s b
    (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2))
    (fun a' b' hab ↦ retained_incoming_tangent_isCompl G φ edge hR WB hRef upper hUpper a
      (retained_seed_endpoints hQ) s he a' b' hab) sel u
  rw [h1] at hev
  exact Int.not_even_one hev

/-- Forbidden `antidiagonal → torus` `indexOneQuotient` is empty. -/
theorem retainedData_incoming_anti_to_torus_indexOneQuotient_empty
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) {r η : ℝ}
    (sel : MixedStageCobordismRelativeUniformFamilySelection RD inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)
    (x : HamiltonianChord (Q.data p (insert edge s, false)) G.vertexConstraint
      (edgeStage (insert edge s)))
    (y : HamiltonianChord (Q.data p (s, false)) G.vertexConstraint (edgeStage s)) :
    indexOneQuotient RD inLow (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge P₀ (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)))
      (upperEmbedding_range edge hR s) sel
      (incomingFullChord hQ W p s he b 1 x) (incomingFullChord hQ W p s he b 0 y) = ∅ := by
  ext q
  simp only [mem_empty_iff_false, iff_false]
  rintro ⟨u, -, -, -⟩
  exact (incoming_anti_to_torus_isEmpty hQ W p s he b x y).false u


end RetainedSelfParity

end JainFirst.Unconditional.CylindricalEndBlocks
