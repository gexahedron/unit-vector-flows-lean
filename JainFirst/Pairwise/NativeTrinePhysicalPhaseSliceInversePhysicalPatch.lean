module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInversePhysicalCompare
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseTargetCutoff
public import JainFirst.Native.StripAnalysis.StripThreePieceDefect
import all JainFirst.Pairwise.TrineHeightGluingLocalModels

/-! The exact original cut/patch operators simultaneously have small
forward and reverse defects, on every retained physical centre. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface NativeInterface.V2 Native.StripAnalysis
open JainFirst.Analysis JainFirst.Native.Slice.Block JainFirst.StripGluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
  (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

local notation "eL" => I.left_alignment
local notation "eR" => I.right_alignment
local notation "Packet" => TrineGluingNonlinearTubeData
  L.component R.component ψ B eL eR I.middle_data I.whole_data
    I.radius I.neighbourhood I.chart_radius
local notation "J" => chordSplicedFibreJacobian D hσ ψ L.component.tube R.component.tube eL eR
local notation "Out" => fun ℓ i ↦ spatialSpliceToWholeFrame eL eR (J ℓ) i
local notation "In" => fun ℓ i ↦ spatialSpliceFromWholeFrame eL eR (J ℓ) i
local notation "shift" => fun ℓ : ℝ ↦ (![ℓ, 0, -ℓ] : Fin 3 → ℝ)
local notation "LocalPlanes" => trineHeightGluingLocalPlanes L R B
local notation "N" => trineHeightGluingLocalCoefficients L R ψ
local notation "Planes" => chordSplicedPlanes D hσ ψ L.component.tube R.component.tube eL eR B

/-- All the canonical cut maps of a retained packet; the actual norm
and small-defect bounds use one uniform cap on the patch maps. -/
structure RetainedPhaseInversePatches {ℓ : ℝ} (C : Packet ℓ) (K η : ℝ) where
  patch : ∀ i, StripFibreMap (shiftedStripPlanes (LocalPlanes i) (shift ℓ i)) (Planes ℓ)
  cut : ∀ i, StripFibreMap (Planes ℓ) (shiftedStripPlanes (LocalPlanes i) (shift ℓ i))
  patch_eq : ∀ i, (patch i).toFun = fun z ↦ threeStripSourceWeight ℓ i z.1 • Out ℓ i z
  cut_eq : ∀ i, (cut i).toFun = fun z ↦ threeStripTargetWeight ℓ i z.1 • In ℓ i z
  partition : ∀ᵐ z ∂ν, ∀ v : Fibre, ∑ i, (patch i).toFun z ((cut i).toFun z v) = v
  patch_bound : ∀ i, ‖(patch i).sourceMap 0 4‖ ≤ K
  forward : ∀ i, ∀ᵐ z ∂ν,
    ‖(stripSmoothWeightSpliceSymbol C.coefficient δ z).comp
      (stripFibreJetField (patch i).toFun z) -
      ((patch i).toFun z).comp (N i (z + (shift ℓ i, 0)))‖ ≤ η
  reverse : ∀ i, ∀ᵐ z ∂ν,
    ‖(N i (z + (shift ℓ i, 0))).comp (stripFibreJetField (cut i).toFun z) -
      ((cut i).toFun z).comp (stripSmoothWeightSpliceSymbol C.coefficient δ z)‖ ≤ η

private theorem retained_localSymbol_ds (i : Fin 3) :
    ∀ᵐ z ∂ν, ∀ v : Fibre, N i z (0, v, 0) = v := by
  fin_cases i
  · filter_upwards [stripDirectionalSymbol_ae L.coefficient (-δ), L.coefficient_literal]
      with z hd hc v
    change stripDirectionalSymbol L.coefficient (-δ) z (0,v,0) = v
    rw [hd, hc]
    simp
  · let J₀ := triangleProductStructure.chartPushforward ψ.toOpenPartialHomeomorph 0
    filter_upwards [stripSmoothWeightSpliceSymbol_ae (constantStripJetSymbol J₀) δ,
      constantStripJetSymbol_ae J₀] with z hw hc v
    change stripSmoothWeightSpliceSymbol (constantStripJetSymbol J₀) δ z (0,v,0) = v
    rw [hw, hc]
    simp
  · filter_upwards [stripDirectionalSymbol_ae R.coefficient δ, R.coefficient_literal]
      with z hd hc v
    change stripDirectionalSymbol R.coefficient δ z (0,v,0) = v
    rw [hd, hc]
    simp

private theorem retained_frame_inverse_on_interior {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (C : Packet ℓ) (i : Fin 3) {z : Point}
    (hz : z ∈ spatialSpliceFramePatch ℓ i ∩ Floer.openStrip) :
    LeftInverse (Out ℓ i z) (In ℓ i z) ∧ LeftInverse (In ℓ i z) (Out ℓ i z) := by
  fin_cases i
  · exact ⟨(eL).symm_apply_apply, (eL).apply_symm_apply⟩
  · have hs : |z.1| < 7 * ℓ / 16 := hz.1
    have hJ := (C.frame_literal z (Ioo_subset_Icc_self hz.2)
      (by linarith : |z.1| ≤ ℓ / 2)).2
    exact ⟨fun x ↦ DFunLike.congr_fun hJ.inverse_comp_self x,
      fun x ↦ DFunLike.congr_fun hJ.self_comp_inverse x⟩
  · exact ⟨(eR).symm_apply_apply, (eR).apply_symm_apply⟩

theorem exists_retainedPhaseInverse_patches
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (hδ : 0 ≤ δ)
    (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0) :
    ∃ K > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop, 16 ≤ ℓ ∧
      ∀ C : Packet ℓ, Nonempty (RetainedPhaseInversePatches L R ψ B I C K η) := by
  obtain ⟨c₀,c₁,c₂,c₃,hc₀,hc₁,hc₂,hc₃,hFrames⟩ :=
    exists_retainedPhaseInverse_frameBounds L R ψ B I
  let k := cutoffDerivativeBound
  have hk : 0 ≤ k := cutoffDerivativeBound_nonneg
  let K := 1 + c₀ + c₁ + (64 * k) * c₀
  let c := 1 + c₂ * (c₂ + c₃)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c₂ * (c₂ + c₃) ≤ c := by dsimp [c]; linarith
  refine ⟨K, by dsimp [K]; positivity, fun η hη ↦ ?_⟩
  let γ := min (η / 2) (η / (2 * c))
  have hγ : 0 < γ := lt_min (half_pos hη) (div_pos hη (by positivity))
  have hγL : γ ≤ η / 2 := min_le_left _ _
  have hγR : c₂ * (γ * (c₂ + c₃)) ≤ η / 2 := by
    calc
      _ = γ * (c₂ * (c₂ + c₃)) := by ring
      _ ≤ γ * c := mul_le_mul_of_nonneg_left hc' hγ.le
      _ ≤ (η / (2 * c)) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc.le
      _ = _ := by field_simp [hc.ne']
  have hForward := eventually_retainedPhaseInverse_forwardComparison L R ψ B I
    ε hε hπ hH hRound hδ hx hzero γ hγ
  let T := max 16 (max (2 * (64 * k) * c₀ / η) (2 * (32 * k) * c₂ / η))
  filter_upwards [hFrames, hForward, eventually_ge_atTop T] with ℓ hNorm hF hℓ
  have h16 : 16 ≤ ℓ := (le_max_left _ _).trans hℓ
  have hPos : 0 < ℓ := by linarith
  have hs₀ : (64 * k / ℓ) * c₀ ≤ η / 2 := by
    have hh := ((le_max_left (2 * (64 * k) * c₀ / η) _).trans (le_max_right 16 _)).trans hℓ
    have hh' := (div_le_iff₀ hη).mp hh
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hPos).mpr (by nlinarith only [hh'])
  have hs₂ : (32 * k / ℓ) * c₂ ≤ η / 2 := by
    have hh := ((le_max_right _ (2 * (32 * k) * c₂ / η)).trans (le_max_right 16 _)).trans hℓ
    have hh' := (div_le_iff₀ hη).mp hh
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hPos).mpr (by nlinarith only [hh'])
  refine ⟨h16, fun C ↦ ?_⟩
  have hJS : ContDiffOn ℝ ∞ (J ℓ) (spatialSpliceFramePatch ℓ 1 ∩ Floer.closedStrip) :=
    C.frame_smooth.mono (fun z hz ↦
      ⟨show |z.1| ≤ ℓ / 2 from
        (show |z.1| < 7 * ℓ / 16 from hz.1).le.trans (by linarith only [hPos]), hz.2⟩)
  have hJI (z : Point) (hz : z ∈ spatialSpliceFramePatch ℓ 1 ∩ Floer.closedStrip) :
      (J ℓ z).IsInvertible := by
    have hh : |z.1| < 7 * ℓ / 16 := hz.1
    exact (C.frame_literal z hz.2 (by linarith)).2
  have hLoc : spatialSpliceModelPlanes (LocalPlanes 0) (LocalPlanes 2) B ℓ =
      (fun i ↦ shiftedStripPlanes (LocalPlanes i) (shift ℓ i)) := by
    funext j
    fin_cases j <;> rfl
  have hMaps := exists_spatialSplice_threeFibreMaps D hσ ψ L.component.tube R.component.tube
    eL eR B h16 C.middle_planes hJS hJI hc₀ hc₁ hc₂ hc₃
    (fun i z hz ↦ (hNorm i z hz).1) (fun i z hz ↦ (hNorm i z hz).2.1)
    (fun i z hz ↦ (hNorm i z hz).2.2.1) (fun i z hz ↦ (hNorm i z hz).2.2.2) 4
  let HasMaps (P' : Fin 3 → Bool → ℝ → Submodule ℝ Fibre) : Prop :=
    ∃ (patch : ∀ i, StripFibreMap (P' i) (Planes ℓ))
      (cut : ∀ i, StripFibreMap (Planes ℓ) (P' i)),
        (∀ i, (patch i).toFun = fun z ↦ threeStripSourceWeight ℓ i z.1 • Out ℓ i z) ∧
        (∀ i, (cut i).toFun = fun z ↦ threeStripTargetWeight ℓ i z.1 • In ℓ i z) ∧
        (∀ᵐ z ∂ν, ∀ v : Fibre, ∑ i, (patch i).toFun z ((cut i).toFun z v) = v) ∧
        ∀ i, ‖(patch i).sourceMap 0 4‖ ≤ c₀ + c₁ + (64 * k) * c₀ ∧
          ‖(cut i).targetMap 4‖ ≤ c₂
  have hMaps' : HasMaps (fun i ↦ shiftedStripPlanes (LocalPlanes i) (shift ℓ i)) :=
    Eq.mp (congrArg HasMaps hLoc) hMaps
  obtain ⟨patch,cut,hb,ha,hPart,hB⟩ := hMaps'
  have hOut (j : Fin 3) : ContDiffOn ℝ ∞ (Out ℓ j)
      (spatialSpliceFramePatch ℓ j ∩ Floer.closedStrip) := by
    fin_cases j
    · exact contDiffOn_const
    · exact hJS.clm_inverse hJI
    · exact contDiffOn_const
  have hIn (j : Fin 3) : ContDiffOn ℝ ∞ (In ℓ j)
      (spatialSpliceFramePatch ℓ j ∩ Floer.closedStrip) := by
    fin_cases j
    · exact contDiffOn_const
    · exact hJS
    · exact contDiffOn_const
  have hA : ∀ᵐ z ∂ν, ∀ v : Fibre, stripSmoothWeightSpliceSymbol C.coefficient δ z (0,v,0) = v := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae C.coefficient δ, C.coefficient_ds]
      with z hz hds v
    simpa only [smul_zero, sub_zero, hds v] using hz (0, v, 0)
  refine ⟨⟨patch,cut,hb,ha,hPart,fun j ↦ (hB j).1.trans (by dsimp [K]; linarith),?_,?_⟩⟩
  · intro j
    apply (norm_threeStripSource_cutoff_symbol_defect hPos j (patch j)
      (spatialSpliceFramePatch ℓ j) (isOpen_spatialSpliceFramePatch ℓ j) (Out ℓ j) (hb j)
      (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hPos j) (hOut j)
      (stripSmoothWeightSpliceSymbol C.coefficient δ) (N j) (shift ℓ j)
       hγ.le hc₀ (fun z hz ↦ (hNorm j z hz).1) hA (hF C j)).mono
    intro z hz
    exact hz.trans (by linarith only [hγL, hs₀])
  · intro j
    have hReverse : ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch ℓ j →
        ‖(N j (z+(shift ℓ j,0))).comp (stripFibreJetField (In ℓ j) z) -
          (In ℓ j z).comp (stripSmoothWeightSpliceSymbol C.coefficient δ z)‖ ≤
            c₂ * (γ * (c₂+c₃)) := by
      filter_upwards [hF C j, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
        with z hf hz hp
      have hh : ∀ᶠ w in 𝓝 z, w ∈ spatialSpliceFramePatch ℓ j ∩ Floer.openStrip :=
        inter_mem ((isOpen_spatialSpliceFramePatch ℓ j).mem_nhds hp)
          ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      have hd : spatialSpliceFramePatch ℓ j ∩ Floer.closedStrip ∈ 𝓝 z :=
        mem_of_superset hh (inter_subset_inter_right _ (fun _ hw ↦ Ioo_subset_Icc_self hw))
      have hInv : ∀ᶠ w in 𝓝 z,
          LeftInverse (Out ℓ j w) (In ℓ j w) ∧ LeftInverse (In ℓ j w) (Out ℓ j w) :=
        hh.mono (fun _ hw ↦ retained_frame_inverse_on_interior L R ψ B I hPos.le C j hw)
      have hOutAt : DifferentiableAt ℝ (Out ℓ j) z :=
        ((hOut j z ⟨hp,Ioo_subset_Icc_self hz⟩).contDiffAt hd).differentiableAt (by simp)
      have hInAt : DifferentiableAt ℝ (In ℓ j) z :=
        ((hIn j z ⟨hp,Ioo_subset_Icc_self hz⟩).contDiffAt hd).differentiableAt (by simp)
      exact norm_reverse_frameSymbol_defect_le hOutAt hInAt
        (hInv.mono (fun _ h ↦ h.1)) (hInv.mono (fun _ h ↦ h.2))
        (stripSmoothWeightSpliceSymbol C.coefficient δ z) (N j (z+(shift ℓ j,0)))
        hγ.le (hNorm j z ⟨hp,hz⟩).2.2.1 (hNorm j z ⟨hp,hz⟩).2.2.2 (hf hp)
    have hLocal := (measurePreserving_nativeStripShift (shift ℓ j)).quasiMeasurePreserving.tendsto_ae.eventually
      (retained_localSymbol_ds L R ψ j)
    apply (norm_canonical_target_cutoff_symbol_defect hPos j (cut j) (In ℓ j) (ha j)
      (hIn j) (stripSmoothWeightSpliceSymbol C.coefficient δ) (N j) (shift ℓ j)
      (by positivity) hc₂ (fun z hz ↦ (hNorm j z hz).2.2.1) hLocal hReverse).mono
    intro z hz
    exact hz.trans (by linarith only [hγR, hs₂])

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
