module

public import JainFirst.Unconditional.ContinuationActualIndex.ActualPositiveWeightContraction
public import JainFirst.Unconditional.ContinuationActualIndex.NormalizedFrozenSignedTest
public import JainFirst.Unconditional.ContinuationActualIndex.CompactSplicedPrincipal
public import JainFirst.Unconditional.ContinuationActualIndex.SelectedTraceProjectors
public import JainFirst.Unconditional.ContinuationActualIndex.SplicedAreaTrace
public import JainFirst.Unconditional.ContinuationActualIndex.FrozenShearEnd

/-!
# Same selected cylindrical state index and its literal normalized edge planes

Keep the exact retained positive weight for the native operator. Each tested
spectral gap is its own original endpoint gap. The compact splice uses the
two actual gains and the normalized state traces only read the original
tangent planes through this same invertible fibre map.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer Floer.V4 GraphTrace Native.StripAnalysis Native.Slice.Block
  JainFirst.Unconditional.ContinuationActualIndex JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 4800000

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Endo" => (Fibre →L[ℝ] Fibre)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Jet" => Fibre × Fibre × Fibre
local notation "Width" => Icc (0 : ℝ) 1
local notation "edge" b => ite (b = true) (1 : ℝ) 0
local notation "face" d => ite (d = true) chordFinish chordStart
local notation "tail" d => ite (d = true) (atTop : Filter ℝ) atBot
local notation "ωE" => (nativeLiftedCollarForm.prod (sphereProductForm D))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

set_option quotPrecheck false in
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- Literally the same constant physical end traces through the shear at
their actual lower- and upper-side time coordinates. -/
def continuationIndexNormalizedEndPlanes
    (Q : Bool → Bool → Submodule ℝ Fibre) (gain : Bool → ℝ) :
    Bool → Bool → Submodule ℝ Fibre :=
  fun d b ↦ (Q d b).comap (continuationIndexFibreShear (D := D) ((edge b) * gain d)).toLinearMap

/-- Keep the normalization, all C¹ trace data for excision, and the two
literal spectral gaps when comparing the original completed index to the
internal unweighted constant principal operator. -/
theorem selectedSplicedStateIndex_eq_constantWithTraceReadback
    (hω : (ωE).IsNondegenerate) (p : Target)
    (J : C(Square,AlmostComplexStructure Fibre))
    (hJ : ∀ q, (hω.symplecticFormAt p).Compatible (J q))
    (hJs : ContDiffOn ℝ ∞ (stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint)) closedStrip)
    (J₀ : AlmostComplexStructure Fibre) (hJ₀ : (hω.symplecticFormAt p).Compatible J₀)
    (P : Bool → ℝ → Submodule ℝ Fibre) (Q : Bool → Bool → Submodule ℝ Fibre)
    (hLag : ∀ b s, (hω.symplecticFormAt p).IsLagrangian (P b s))
    (hQLag : ∀ d b, (hω.symplecticFormAt p).IsLagrangian (Q d b))
    (X : Bool → ℝ → Endo) (XE : Bool → Bool → Endo)
    (hX : ∀ b, ContDiff ℝ ∞ (X b))
    (hXrange : ∀ b s, (X b s).range = P b s)
    (hXErange : ∀ d b, (XE d b).range = Q d b)
    (hXi : ∀ b s x, X b s (X b s x) = X b s x)
    (hXEi : ∀ d b x, XE d b (XE d b x) = XE d b x)
    {r : ℝ} (hr : 0 < r)
    (hXRate : ∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
      ‖X b s - XE d b‖ + ‖deriv (X b) s‖ ≤ C * Real.exp (-r * |s|))
    (gain : Bool → ℝ) (S : Point → Endo) (hS : ContinuousOn S closedStrip)
    (JEnd SEnd : Bool → ℝ → Endo)
    (hCancel : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : Fibre,
      JEnd d t (deriv (fun t ↦ continuationIndexFibreShear (D := D) (t * gain d)) t x) +
      SEnd d t (continuationIndexFibreShear (t * gain d) x) = 0)
    (hCoeffRate : ∀ d, ∃ C ≥ 0, ∀ᶠ s in tail d, ∀ t ∈ Width,
      ‖stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint) (s,t) - JEnd d t‖ +
      ‖S (s,t) - SEnd d t‖ ≤ C * Real.exp (-r * |s|))
    (Jspec : Bool → ℝ → AlmostComplexStructure Fibre)
    (hFace : ∀ d t, t ∈ Width →
      (J (face d,chordParameter t)).transport
        (continuationIndexFibreShearEquiv ((chordParameter t : ℝ)*gain d)).symm.toLinearEquiv =
        Jspec d t)
    (hSmoothSpec : ∀ d, ContDiffOn ℝ ∞
      (fun t ↦ (Jspec d t).toLinearMap.toContinuousLinearMap) Width)
    (gap : Bool → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (hGap : ∀ d, δ < gap d)
    (hSpec : let _ : CompleteSpace Fibre := FiniteDimensional.completeSpace ℝ Fibre
      ∀ d a, |a| < gap d → StripGluing.TransverseChordPlanes (shiftGenerator (Jspec d) a)
        (continuationIndexNormalizedEndPlanes Q gain d false)
        (continuationIndexNormalizedEndPlanes Q gain d true))
    (M : Lp (Jet →L[ℝ] Fibre) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ x : Jet, M z x = x.2.1 +
      stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint) z x.2.2 + S z x.1) :
    let P' := continuationIndexNormalizedPlanes P (gain false) (gain true)
    let Q' := continuationIndexNormalizedEndPlanes Q gain
    let L' := stripConstantPrincipal J₀.toLinearMap.toContinuousLinearMap 0 P' 4
    (stripJetOperator δ P 4 M).IsFredholm ∧ L'.IsFredholm ∧
    (stripJetOperator δ P 4 M).index = L'.index ∧
    (∀ b s, (hω.symplecticFormAt p).IsLagrangian (P' b s)) ∧
    (∀ d b, (hω.symplecticFormAt p).IsLagrangian (Q' d b)) ∧
    (∀ d, Disjoint (Q' d false) (Q' d true)) ∧
    (∀ b s, (P' b s).map (continuationIndexSplicedShear (gain false) (gain true)
      (s,edge b)).toLinearMap = P b s) ∧
    (∀ d b, (Q' d b).map (continuationIndexFibreShear ((edge b) * gain d)).toLinearMap = Q d b) ∧
    ∃ (Y : Bool → ℝ → Endo) (YE : Bool → Bool → Endo),
      (∀ b s, (Y b s).range = P' b s) ∧ (∀ d b, (YE d b).range = Q' d b) ∧
      (∀ d b x, YE d b (YE d b x) = YE d b x) ∧ (∀ b, ContDiff ℝ ∞ (Y b)) ∧
      (∀ d b, ∃ C > (0 : ℝ), ∀ᶠ s in tail d,
        ‖Y b s - YE d b‖ + ‖deriv (Y b) s‖ ≤ C * Real.exp (-r * |s|)) := by
  dsimp only
  let σ := hω.symplecticFormAt p
  let am := gain false
  let ap := gain true
  let P' := continuationIndexNormalizedPlanes P am ap
  let Q' := continuationIndexNormalizedEndPlanes Q gain
  let E (d : Bool) (t : ℝ) := continuationIndexFibreShear (D := D) (t * gain d)
  have hEqGain (d : Bool) : (if d then ap else am) = gain d := by cases d <;> rfl
  obtain ⟨J',hJ',hJs',hInter,hLeft,hRight⟩ :=
    exists_continuationIndex_compactSplicedCompatiblePrincipal hω p J hJ hJs am ap
  obtain ⟨A,B,hA,_hB,hBA,hAB⟩ := exists_continuationIndexSplicedShear_fibreMaps P am ap
  obtain ⟨Y,YE,hY,hYE,hYi,hYEi,hYs,hYR⟩ :=
    exists_continuationIndexSplicedTraceProjectors P Q X XE hX hXrange hXErange hXi hXEi hXRate am ap
  have hYE' (d b : Bool) : (YE d b).range = Q' d b := by
    simpa only [Q',continuationIndexNormalizedEndPlanes,hEqGain] using hYE d b
  have hL' := continuationIndexSplicedShear_normalized_traceLagrangian hω p P hLag am ap
  have hQL' (d b : Bool) : σ.IsLagrangian (Q' d b) := by
    have h := continuationIndexSplicedShear_normalized_traceLagrangian hω p
      (fun b _ ↦ Q d b) (fun b _ ↦ hQLag d b) (gain d) (gain d) b 0
    change σ.IsLagrangian ((Q d b).comap (continuationIndexSplicedShear
      (gain d) (gain d) (0,edge b)).toLinearMap) at h
    rw [continuationIndexSplicedShear_constGain] at h
    exact h
  have hE (d : Bool) : ContDiff ℝ 1 (E d) :=
    ((contDiff_continuationIndexFibreShear (D := D)).comp (contDiff_id.mul contDiff_const)).of_le (by simp)
  have hPlateau (d : Bool) : ∀ᶠ s in tail d, ∀ t ∈ Width, A.toFun (s,t) = E d t := by
    rw [hA]
    cases d
    · filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
      intro t _
      simp [E,am,continuationIndexSplicedShear,Real.smoothTransition.zero_of_nonpos hs]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
      intro t _
      simp [E,ap,continuationIndexSplicedShear,Real.smoothTransition.one_of_one_le hs]
  have hRaw (z : Point) (hz : z ∈ openStrip) (x : Fibre) :
      stripAlmostComplexPrincipal (J ∘ continuationIndexCompactifiedPoint) z (A.toFun z x) =
        A.toFun z (J' (continuationIndexCompactifiedPoint z) x) := by
    rw [hA]
    have ht : (chordParameter z.2 : ℝ) = z.2 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hz))
    have H := hInter z.1 (chordParameter z.2) x
    rw [ht] at H
    exact H
  have hFace' (d : Bool) (t : ℝ) (ht : t ∈ Width) : J' (face d,chordParameter t) = Jspec d t := by
    cases d
    · exact (hLeft (chordParameter t)).trans (hFace false t ht)
    · exact (hRight (chordParameter t)).trans (hFace true t ht)
  have hSmooth' (d : Bool) : ContDiffOn ℝ ∞
      (fun t ↦ (J' (face d,chordParameter t)).toLinearMap.toContinuousLinearMap) Width :=
    (hSmoothSpec d).congr fun t ht ↦ by rw [hFace' d t ht]
  have hTran := normalizedFrozenTransverse_of_actualClosedWidth J' Jspec hFace' Q' gap hSpec
  have hDisjoint (d : Bool) : Disjoint (Q' d false) (Q' d true) :=
    normalizedFrozenPlanes_disjoint_of_zeroShift (fun t ↦ J' (face d,chordParameter t)) _ _
      (hTran d 0 (by simpa only [abs_zero] using hδ.trans_lt (hGap d)))
  have hSign := normalizedFrozenSignedTest_of_retainedEndTransversality σ J' hJ' Q' hQL' hSmooth' gap hGap hTran
  have h := actualRetainedWeight_index_of_gaugedCompactifiedPrincipal σ J' hJ' J₀ hJ₀
    P P' hL' Y Q' YE hY hYE' hYi hYEi hYs hQL' hDisjoint hr hYR A B hBA hAB hJs'
    _ S hJs.continuousOn hS hRaw E JEnd SEnd hE hPlateau hCancel hCoeffRate M hM hδ hSign
  have hRestore (b : Bool) (s : ℝ) :
      (P' b s).map (continuationIndexSplicedShear am ap (s,edge b)).toLinearMap = P b s := by
    apply Submodule.ext
    intro v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hv
      have hx := hAB (s,edge b) v
      rw [hA] at hx
      refine ⟨B.toFun (s,edge b) v, ?_, hx⟩
      change continuationIndexSplicedShear am ap (s,edge b) (B.toFun (s,edge b) v) ∈ P b s
      rwa [hx]
  have hRestoreEnd (d b : Bool) :
      (Q' d b).map (continuationIndexFibreShear ((edge b) * gain d)).toLinearMap = Q d b := by
    apply Submodule.ext
    intro v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hv
      let q := (edge b) * gain d
      let e := continuationIndexFibreShearEquiv (D := D) q
      have he : e (e.symm v) = v := e.apply_symm_apply v
      exact ⟨e.symm v, by change e (e.symm v) ∈ Q d b; rwa [he],he⟩
  exact ⟨h.1,h.2.2,h.2.1,hL',hQL',hDisjoint,hRestore,hRestoreEnd,Y,YE,hY,hYE',hYEi,hYs,hYR⟩

end JainFirst.Pairwise.NativeCylindricalSelectedComparison

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedSplicedStateIndex_eq_constantWithTraceReadback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedSplicedStateIndex_eq_constantWithTraceReadback
