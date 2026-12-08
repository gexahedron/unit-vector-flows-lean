module

public import JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscWOrdinaryUniformFeatures
public import JainFirst.Unconditional.DiscNonlinear.RetainedNativeDiscUniformMidpointFeatures
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients

/-! Uniform bound for the genuine ordinary ambient tube operators on the
same native points used by the measured W. The compact set is the primary
projection of W's already retained compact scaled feature support. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.DiscNonlinear

open Floer Floer.V4 _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open NativeInterface.V2 NativeDiscFacePreglue JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Tg" => RetainedOrdinaryDiscTag P
local notation "Input" => NativeDiscScaledSpatialInput E
local notation "Primary" => (RoundGraphSpatialFeature E × Fibre)
local notation "o" => (stripTransportMidpoint,stripTransportMidpoint)

/-- The same W's original horizontal, vertical and Gram operators are
bounded simultaneously on a common physical fibre ball. No comparison
with a different chart or a non-native evaluation is used. -/
theorem RetainedJointOriginalDiscW.exists_ordinary_uniform_native_tube_operators
    (W : RetainedJointOriginalDiscW P δ) (hw : StageWeight G φ P δ) :
    ∃ (r C : ℝ), 0 < r ∧ r < W.radius ∧ 0 < C ∧
      ∀ (j : Tg) (node ε : ℝ) (hε : 0 < ε), ε ≤ 1 →
        let A := retainedNativeDiscAxes G φ axes εL j.1
        let m := ordinaryDiscFaceCore j.2.2.2 node hε
        let T := ((W.ordinary j.1).frames j.2).transport node ε hε
        let Q := ((W.ordinary j.1).rows j.2 node ε hε).val
        ∀ z ∈ Floer.closedStrip, ∀ v : Fibre, ‖v‖ ≤ r →
          let χ := mixedStageCompatibleCoreSpatialFeatureMap G A m T z
          let x := (χ,v)
          let f := fun k : Fibre ↦ sphereProductInclusion D (Q.tube.tube (z,k))
          f = (fun k ↦ mixedStageCompatibleCoreSpatialAmbient G φ A m (χ,k)) ∧
          fderiv ℝ f v = fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ A m) x ∧
          (∀ k, mixedStageCompatibleCoreSpatialRead G φ A m x (fderiv ℝ f v k) = k) ∧
          ‖mixedStageCompatibleCoreSpatialHorizontal G φ A m x‖ ≤ C ∧
          ‖fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ A m) x‖ ≤ C ∧
          ‖mixedStageCompatibleCoreSpatialRead G φ A m x‖ ≤ C := by
  classical
  obtain ⟨r,K,hr,hrW,hK,hUse⟩ := W.exists_ordinary_scaled_compact_support hw
  have hFin (s : Finset E) : Finite (RetainedOrdinaryDiscCarrier P s) :=
    finite_retainedOrdinaryDiscCarrier P s
  have : Finite Tg := by unfold RetainedOrdinaryDiscTag; infer_instance
  let _ := Fintype.ofFinite Tg
  let A (j : Tg) := retainedNativeDiscAxes G φ axes εL j.1
  let m₀ (j : Tg) := ordinaryDiscFaceCore j.2.2.2 0 (one_pos : (0:ℝ)<1)
  let K₀ (j : Tg) : Set Primary := nativeDiscScaledSpatialPrimary '' K j
  have hπ : Continuous (nativeDiscScaledSpatialPrimary (E := E)) := by
    unfold nativeDiscScaledSpatialPrimary
    fun_prop
  have hK₀ (j : Tg) : IsCompact (K₀ j) := (hK j).image hπ
  have hK₀dom (j : Tg) :
      K₀ j ⊆ mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A j) (m₀ j) :=
    (Set.image_subset_iff.mpr (hUse j 0 1 (one_pos : (0:ℝ)<1) le_rfl).1)
  have hBound (j : Tg) : ∃ B : ℝ, 0 < B ∧ ∀ x ∈ K₀ j,
      ‖mixedStageCompatibleCoreSpatialHorizontal G φ (A j) (m₀ j) x‖ ≤ B ∧
      ‖fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ (A j) (m₀ j)) x‖ ≤ B ∧
      ‖mixedStageCompatibleCoreSpatialRead G φ (A j) (m₀ j) x‖ ≤ B := by
    obtain ⟨cH,hH⟩ := (hK₀ j).exists_bound_of_continuousOn
      (contDiff_mixedStageCompatibleCoreSpatialHorizontal G φ (A j) (m₀ j)).continuous.continuousOn
    obtain ⟨cV,hV⟩ := (hK₀ j).exists_bound_of_continuousOn
      (contDiff_mixedStageCompatibleCoreSpatialVertical G φ (A j) (m₀ j)).continuous.continuousOn
    obtain ⟨cR,hR⟩ := (hK₀ j).exists_bound_of_continuousOn
      ((contDiffOn_mixedStageCompatibleCoreSpatialRead G φ (A j) (m₀ j)).continuousOn.mono (hK₀dom j))
    let B := 1 + max 0 (max cH (max cV cR))
    have hPos : 0 < B := by dsimp [B]; linarith [le_max_left (0:ℝ) (max cH (max cV cR))]
    refine ⟨B,hPos,fun x hx ↦ ?_⟩
    have h₀ : max cH (max cV cR) ≤ B := by
      dsimp [B]
      linarith [le_max_right (0:ℝ) (max cH (max cV cR))]
    exact ⟨(hH x hx).trans ((le_max_left _ _).trans h₀),
      (hV x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans h₀),
      (hR x hx).trans (((le_max_right _ _).trans (le_max_right _ _)).trans h₀)⟩
  choose B hBpos hB using hBound
  let C := 1 + ∑ j : Tg, B j
  have hSum : 0 ≤ ∑ j : Tg, B j := Finset.sum_nonneg (fun j _ ↦ (hBpos j).le)
  have hC : 0 < C := by dsimp [C]; linarith
  have hBC (j : Tg) : B j ≤ C := by
    have h : B j ≤ ∑ k : Tg, B k :=
      Finset.single_le_sum (fun k _ ↦ (hBpos k).le) (Finset.mem_univ j)
    dsimp [C]
    linarith
  refine ⟨r,C,hr,hrW,hC,?_⟩
  intro j node ε hε hε₁
  dsimp only
  intro z hz v hv
  let m := ordinaryDiscFaceCore j.2.2.2 node hε
  let T := ((W.ordinary j.1).frames j.2).transport node ε hε
  let q₀ := mixedStageCompatibleCoreSpatialJetAt G (A j) m T z
  let a := faceSourceFactor j.2.2.1 node ε z
  let q : Input := (((q₀.1,(a • q₀.2.1,a • q₀.2.2)),a),v)
  let x : Primary := (mixedStageCompatibleCoreSpatialFeatureMap G (A j) m T z,v)
  have hq : q ∈ K j := (hUse j node ε hε hε₁).2 z hz v hv
  have hx : x ∈ K₀ j := ⟨q,hq,rfl⟩
  have hHam := retainedNativeDiscAxes_hamiltonian hw j.2.1
  have hMid : (m₀ j).straightened (A j) o = m.straightened (A j) o :=
    (ordinaryDiscFace_straightened_transport_midpoint j.2.2.2 hHam 0
      (one_pos : (0:ℝ)<1)).trans
      (ordinaryDiscFace_straightened_transport_midpoint j.2.2.2 hHam node hε).symm
  have hEq := nativeDiscSpatialAmbient_eq_of_midpoint G φ (A j) (m₀ j) (w := m) hMid
  let Q := ((W.ordinary j.1).rows j.2 node ε hε).val
  let f := fun k : Fibre ↦ sphereProductInclusion D (Q.tube.tube (z,k))
  have hTube : Q.tube.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ (A j) m T :=
    ((W.ordinary j.1).rows j.2 node ε hε).property.2.2.1
  have hMap : f = (fun k ↦ mixedStageCompatibleCoreSpatialAmbient G φ (A j) m (x.1,k)) := by
    funext k
    have h := congrFun (mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ (A j) m T
      (stripParameter z.1,chordParameter z.2)) k
    change sphereProductInclusion D (Q.tube.tube (z,k)) =
      mixedStageCompatibleCoreSpatialAmbient G φ (A j) m
        (mixedStageCompatibleCoreSpatialFeatureMap G (A j) m T z,k)
    simpa only [mixedStageCompatibleCoreSpatialFeatureMap,Function.comp_apply,
      ← hTube,Q.tube.compactTube_pullback] using h.symm
  have hDeriv : fderiv ℝ f v =
      fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ (A j) m) x := by
    rw [hMap]
    exact (hasFDerivAt_fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ (A j) m)
      (p := x) ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ (A j) m).differentiable
        (by simp) x)).fderiv
  have hxdom : x ∈ mixedStageCompatibleCoreSpatialCoefficientDomain G φ (A j) m :=
    ((hUse j node ε hε hε₁).1 hq)
  have hInv (k : Fibre) :
      mixedStageCompatibleCoreSpatialRead G φ (A j) m x (fderiv ℝ f v k) = k := by
    rw [hDeriv]
    exact mixedStageCompatibleCoreSpatialRead_apply G φ (A j) m x hxdom k
  refine ⟨hMap,hDeriv,hInv,?_⟩
  obtain ⟨hH,hV,hR⟩ := hB j x hx
  change ‖mixedStageCompatibleCoreSpatialHorizontal G φ (A j) m x‖ ≤ C ∧
    ‖fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ (A j) m) x‖ ≤ C ∧
    ‖mixedStageCompatibleCoreSpatialRead G φ (A j) m x‖ ≤ C
  unfold mixedStageCompatibleCoreSpatialHorizontal at hH ⊢
  unfold mixedStageCompatibleCoreSpatialRead at hR ⊢
  rw [hEq] at hH hV hR
  exact ⟨hH.trans (hBC j),hV.trans (hBC j),hR.trans (hBC j)⟩

/-- info: 'JainFirst.Unconditional.DiscNonlinear.RetainedJointOriginalDiscW.exists_ordinary_uniform_native_tube_operators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RetainedJointOriginalDiscW.exists_ordinary_uniform_native_tube_operators

end JainFirst.Unconditional.DiscNonlinear
