module

public import JainFirst.Floer.V4.PairExistence.RoundGraphCompactNeck
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativePreglueTails
public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceTube
public import JainFirst.Floer.V4.PairExistence.SpatialChordSpliceTrace
public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationChartTrace
public import JainFirst.Floer.V4.PairExistence.StripProductTransportTailC1
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.RoundGraphStripSpatialFormula
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.GluingSpliceComparison
import JainFirst.Floer.V4.PairExistence.CompactChordSpliceActualFrame

/-! A uniform actual fibre chart around the two-component physical
pregluing, retaining both nonlinear brane traces. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2
open TauCeti.Floer (contDiff_pregluingCutoff pregluingCutoff pregluingCutoff_of_le_neg_one
  pregluingCutoff_of_one_le)

set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8900000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Raw" => (D → Fin 3 → ℝ)
local notation "Rotation" => (D → Matrix (Fin 3) (Fin 3) ℝ)
local notation "Features" => (ℝ × (Raw × Rotation))
local notation "PairFeatures" => (Features × Features × ℝ)
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "A₀" => roundGraphHeightPairData G φ X Y
local notation "L" X => V2.decoratedLabels G X
local notation "Brane" b => (L (ite (b = true) Y X))
local notation "time" b => (ite (b = true) (1 : ℝ) 0)
local notation "Shape" => (fun (w : Point) ↦ w.1 ∈ Ioo (-2 : ℝ) 2)
local notation "Chart" => PartialDiffeomorph Iₛ 𝓘(ℝ,Fibre) Mₛ Fibre ∞

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (A : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (hA : A.hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)

variable {δ : ℝ}

private theorem small_ball_mapsTo_equiv (e : Fibre ≃L[ℝ] Fibre) {a r : ℝ}
    (hr : r ≤ a/(1+‖e.toContinuousLinearMap‖)) : MapsTo e (ball 0 r) (ball 0 a) := by
  intro x hx
  rw [mem_ball_iff_norm] at hx ⊢
  simp only [sub_zero] at hx ⊢
  calc
    ‖e x‖ ≤ ‖e.toContinuousLinearMap‖*‖x‖ := e.toContinuousLinearMap.le_opNorm x
    _ ≤ (1+‖e.toContinuousLinearMap‖)*‖x‖ :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
    _ < (1+‖e.toContinuousLinearMap‖)*(a/(1+‖e.toContinuousLinearMap‖)) :=
      mul_lt_mul_of_pos_left (hx.trans_le hr) (by positivity)
    _ = a := by field_simp

private theorem roundGraphChordSource_of_feature
    (p : HeightGraphStripMap G X Y)
    (R : StripProductTransport (heightGraphStripStraightenedMap G X Y φ p))
    (S : SpatialStripTube Iₛ (M := Mₛ) δ (roundGraphSpatialPlanes G φ p R))
    (hS : S.compactTube = roundGraphSpatialCompactTube G φ p R)
    (ψ : Chart) {z : Point} (hz : z ∈ closedStrip) (x : Fibre)
    (hO : (roundGraphSpatialFeatureMap G φ p R z,x) ∈ roundGraphChordReadoutDomain G φ p A ψ) :
    (S.undoHamiltonian A (hσ).isNondegenerate).tube (z,x) ∈ ψ.source := by
  have h := hO.2
  change roundGraphChordReadoutPoint G φ p A
    (roundGraphSpatialFeatures G φ p R (stripParameter z.1,chordParameter z.2),x) ∈ ψ.source at h
  rw [roundGraphChordReadoutPoint_features] at h
  rw [S.undoHamiltonian_tube A (hσ).isNondegenerate hz x,← S.compactTube_pullback z x,hS]
  have he : (chordParameter z.2 : ℝ) = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  simpa only [he] using h

include hA in
private theorem roundGraphChordJacobian_mem_plane
    (p : HeightGraphStripMap G X Y)
    (R : StripProductTransport (heightGraphStripStraightenedMap G X Y φ p))
    (S : SpatialStripTube Iₛ (M := Mₛ) δ (roundGraphSpatialPlanes G φ p R))
    (hS : S.compactTube = roundGraphSpatialCompactTube G φ p R)
    (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
    (hFlat₀ : ψ.toOpenPartialHomeomorph.IsImage (L X) (B false))
    (hFlat₁ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow (A₀) 0 1 ⁻¹' L Y) (B true))
    (side : Bool) (s : ℝ)
    (hSource : (roundGraphSpatialFeatureMap G φ p R (s,time side),0) ∈
      roundGraphChordReadoutDomain G φ p A ψ)
    (hInv : (fiberDerivative (roundGraphChordReadout G φ p A ψ)
      (roundGraphSpatialFeatureMap G φ p R (s,time side),0)).IsInvertible) :
    ∀ y, fiberDerivative (roundGraphChordReadout G φ p A ψ)
      (roundGraphSpatialFeatureMap G φ p R (s,time side),0) y ∈ B side ↔
      y ∈ roundGraphSpatialPlanes G φ p R side s := by
  let z : Point := (s,time side)
  let K := fiberDerivative (roundGraphChordReadout G φ p A ψ) (roundGraphSpatialFeatureMap G φ p R z,0)
  have hw : z ∈ closedStrip := by cases side <;> norm_num [z,closedStrip]
  have hQ : (heightGraphStripStraightenedMap G X Y φ p) (stripParameter s,chordParameter (time side)) ∈ ψ.source := by
    have h := hSource.2
    change roundGraphChordReadoutPoint G φ p A
      (roundGraphSpatialFeatures G φ p R (stripParameter s,chordParameter (time side)),0) ∈ ψ.source at h
    rwa [roundGraphChordReadoutPoint_features_zero G φ p R A hA] at h
  have ht : chordParameter (time side) = if side then chordFinish else chordStart := by
    cases side <;> apply projIcc_of_mem
  have hMap : (roundGraphSpatialPlanes G φ p R side s).map K.toLinearMap = B side := by
    have hRead := roundGraphChordReadout_derivative_eq_rotation G φ p R A hA ψ S hS hw hQ
    change K = _ at hRead
    rw [hRead]
    change (roundGraphSpatialPlanes G φ p R side s).map
      (roundGraphRotationChartTransition G φ p ψ (roundGraphRotationChartParameter G φ p R
        (stripParameter s,chordParameter (time side)))).toLinearMap = B side
    rw [ht]
    rw [ht] at hQ
    cases side
    · exact roundGraphRotationChartTransition_maps_planes G φ p R ψ hFlat₀ hFlat₁ false s hQ
    · exact roundGraphRotationChartTransition_maps_planes G φ p R ψ hFlat₀ hFlat₁ true s hQ
  obtain ⟨e,he⟩ := hInv
  have hKin : Injective K := by
    change e.toContinuousLinearMap = K at he
    rw [← he]
    exact e.injective
  intro y
  change K y ∈ B side ↔ _
  rw [← hMap]
  constructor
  · intro hy
    obtain ⟨v,hv,he⟩ := Submodule.mem_map.1 hy
    exact (hKin he) ▸ hv
  · intro hy
    exact Submodule.mem_map.mpr ⟨y,hy,rfl⟩

include hA in
/-- The same fibre radius works for all sufficiently
large neck lengths. The exterior physical maps use the two original
component charts, and the tube retains the same chosen weight and both
curved brane traces. -/
theorem exists_roundGraphRelative_actual_spliceTube
    {input middle output : HamiltonianChord A (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
    (u : Strip A middle output) (v : Strip A input middle)
    (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y (P₀ := A) u)))
    (U : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y (P₀ := A) v)))
    (S₀ : SpatialStripTube Iₛ (M := Mₛ) δ (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y (P₀ := A) u) T))
    (S₁ : SpatialStripTube Iₛ (M := Mₛ) δ (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y (P₀ := A) v) U))
    (h₀ : S₀.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y (P₀ := A) u) T)
    (h₁ : S₁.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y (P₀ := A) v) U)
    (hδ : 0 ≤ δ) (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
    (hx : middle.val chordStart ∈ ψ.source) (hzero : ψ (middle.val chordStart) = 0)
    (hLower : ψ.toOpenPartialHomeomorph.IsImage (L X) (B false))
    (hUpper : ψ.toOpenPartialHomeomorph.IsImage (chordFlow A 0 1 ⁻¹' L Y) (B true))
    (hRot₀ : ∀ t, T.matrixMap (chordFinish,t) = T.matrixMap (chordFinish,stripTransportMidpoint))
    (hRot₁ : ∀ t, U.matrixMap (chordStart,t) = U.matrixMap (chordStart,stripTransportMidpoint))
    (hMap₀ : S₀.map 0 = u.map) (hMap₁ : S₁.map 0 = v.map)
    {rChart : ℝ} (hrChart : 0 < rChart) (hChart : ball (0 : Fibre) rChart ⊆ ψ.target) :
    let u₀ := HeightGraphStripMap.ofStrip G X Y (P₀ := A) u
    let v₀ := HeightGraphStripMap.ofStrip G X Y (P₀ := A) v
    let fL := roundGraphChordReadout G φ u₀ A ψ
    let fR := roundGraphChordReadout G φ v₀ A ψ
    let a := roundGraphSpatialFeatures G φ u₀ T
    let b := roundGraphSpatialFeatures G φ v₀ U
    ∃ (eL eR : Fibre ≃L[ℝ] Fibre) (r : ℝ) (W : Set PairFeatures), 0 < r ∧ IsOpen W ∧
    (∀ t : ChordInterval, (a (chordFinish,t),0) ∈ roundGraphChordReadoutDomain G φ u₀ A ψ ∧
      fiberDerivative fL (a (chordFinish,t),0) = eL.symm.toContinuousLinearMap ∧ fL (a (chordFinish,t),0) = 0) ∧
    (∀ t : ChordInterval, (b (chordStart,t),0) ∈ roundGraphChordReadoutDomain G φ v₀ A ψ ∧
      fiberDerivative fR (b (chordStart,t),0) = eR.symm.toContinuousLinearMap ∧ fR (b (chordStart,t),0) = 0) ∧
    MapsTo eL (ball 0 r) (ball 0 S₀.radius) ∧ MapsTo eR (ball 0 r) (ball 0 S₁.radius) ∧
    ContDiffOn ℝ ∞ (compactChordSplice fL fR eL eR) (W ×ˢ ball 0 r) ∧
    ∀ᶠ ℓ : ℝ in atTop, ∃ C : SpatialStripTube Iₛ (M := Mₛ) δ
        (chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ),
      C.radius = r ∧
      C.compactTube = chordFlowSplicedCompactTube A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ ∧
      EqOn C.tube (chordFlowSplicedTube A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ)
        (closedStrip ×ˢ univ) ∧
      EqOn (stripMap (C.map 0)) (chordFlowChartPreglue A (hσ) u v ψ ℓ) closedStrip ∧
      (∀ z ∈ closedStrip, |z.1| ≤ ℓ/2 → ∀ x ∈ ball (0 : Fibre) r,
        let N := chordSplicedCoordinate A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
        let q : PairFeatures := (a (stripParameter (z.1+ℓ),chordParameter z.2),
          b (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1)
        q ∈ W ∧ compactChordSplice fL fR eL eR (q,x) = N z x ∧
        N z x ∈ ball 0 rChart ∧ C.tube (z,x) = chordFlowChartTube A ψ (z.2,N z x) ∧
        (fderiv ℝ (N z) x).IsInvertible) ∧
      (let J := chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
       ContDiffOn ℝ ∞ J ({z : Point | |z.1| ≤ ℓ/2} ∩ closedStrip) ∧
       ∀ z ∈ closedStrip, |z.1| ≤ ℓ/2 →
        let q : PairFeatures := (a (stripParameter (z.1+ℓ),chordParameter z.2),
          b (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1)
        J z = fiberDerivative (compactChordSplice fL fR eL eR) (q,0) ∧ (J z).IsInvertible) ∧
      (∀ side : Bool, ∀ s : ℝ, |s| ≤ ℓ/2 →
        let J := chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
        chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ side s =
          (B side).comap (J (s,time side)).toLinearMap) ∧
      (∀ side : Bool, ∀ s : ℝ, ∀ x ∈ ball (0 : Fibre) r,
        x ∈ chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ side s →
        C.tube ((s,time side),x) ∈ Brane side) := by
  let u₀ := HeightGraphStripMap.ofStrip G X Y (P₀ := A) u
  let v₀ := HeightGraphStripMap.ofStrip G X Y (P₀ := A) v
  let w₀ := heightGraphStripStraightenedMap G X Y φ u₀
  let w₁ := heightGraphStripStraightenedMap G X Y φ v₀
  have hw₀ : w₀ = chordFlowStraightenedMap (hσ).isNondegenerate u := by
    apply ContinuousMap.ext
    intro q
    change chordFlow (A₀) (q.2 : ℝ) 0 (u.map q) = chordFlow A (q.2 : ℝ) 0 (u.map q)
    unfold chordFlow chordVectorField
    rw [hA]
  have hw₁ : w₁ = chordFlowStraightenedMap (hσ).isNondegenerate v := by
    apply ContinuousMap.ext
    intro q
    change chordFlow (A₀) (q.2 : ℝ) 0 (v.map q) = chordFlow A (q.2 : ℝ) 0 (v.map q)
    unfold chordFlow chordVectorField
    rw [hA]
  have hEnd₀ (t : ChordInterval) : w₀ (chordFinish,t) = middle.val chordStart := by
    rw [hw₀]; exact chordFlowStraightenedMap_atInput (hσ).isNondegenerate u t
  have hEnd₁ (t : ChordInterval) : w₁ (chordStart,t) = middle.val chordStart := by
    rw [hw₁]; exact chordFlowStraightenedMap_atOutput (hσ).isNondegenerate v t
  obtain ⟨eL,hEL⟩ := exists_roundGraphChordReadout_end_alignment G φ u₀ T A hA ψ S₀ h₀ true
    (middle.val chordStart) hx hEnd₀ hRot₀
  obtain ⟨eR,hER⟩ := exists_roundGraphChordReadout_end_alignment G φ v₀ U A hA ψ S₁ h₁ false
    (middle.val chordStart) hx hEnd₁ hRot₁
  let F₀ := roundGraphChordReadout G φ u₀ A ψ
  let F₁ := roundGraphChordReadout G φ v₀ A ψ
  let O₀ := roundGraphChordReadoutDomain G φ u₀ A ψ
  let O₁ := roundGraphChordReadoutDomain G φ v₀ A ψ
  let FV := compactChordSplice F₀ F₁ eL eR
  let a := roundGraphSpatialFeatures G φ u₀ T
  let b := roundGraphSpatialFeatures G φ v₀ U
  have hLimL (t : ChordInterval) : F₀ (a (chordFinish,t),0) = 0 := by
    change ψ (roundGraphChordReadoutPoint G φ u₀ A (a (chordFinish,t),0)) = 0
    rw [roundGraphChordReadoutPoint_features_zero G φ u₀ T A hA,hEnd₀,hzero]
  have hLimR (t : ChordInterval) : F₁ (b (chordStart,t),0) = 0 := by
    change ψ (roundGraphChordReadoutPoint G φ v₀ A (b (chordStart,t),0)) = 0
    rw [roundGraphChordReadoutPoint_features_zero G φ v₀ U A hA,hEnd₁,hzero]
  obtain ⟨W,r₀,hW,hr₀,hDiff,hWindow,hValid⟩ :=
    exists_roundGraphCompactNeck_ball G φ u₀ v₀ T U A ψ eL eR
      S₀.radius S₁.radius rChart S₀.radius_pos S₁.radius_pos hrChart
      (fun t ↦ ⟨(hEL t).1,(hEL t).2,hLimL t⟩) (fun t ↦ ⟨(hER t).1,(hER t).2,hLimR t⟩)
  let r := min r₀ (min (S₀.radius/(1+‖eL.toContinuousLinearMap‖))
    (S₁.radius/(1+‖eR.toContinuousLinearMap‖)))
  have hr : 0 < r := lt_min hr₀ (lt_min (div_pos S₀.radius_pos (by positivity))
    (div_pos S₁.radius_pos (by positivity)))
  have hr' : ball (0 : Fibre) r ⊆ ball 0 r₀ := ball_subset_ball (min_le_left _ _)
  have heL : MapsTo eL (ball 0 r) (ball 0 S₀.radius) :=
    small_ball_mapsTo_equiv eL ((min_le_right _ _).trans (min_le_left _ _))
  have heR : MapsTo eR (ball 0 r) (ball 0 S₁.radius) :=
    small_ball_mapsTo_equiv eR ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨eL,eR,r,W,hr,hW,fun t ↦ ⟨(hEL t).1,(hEL t).2,hLimL t⟩,
    fun t ↦ ⟨(hER t).1,(hER t).2,hLimR t⟩,heL,heR,hDiff.mono (prod_mono_right hr'),?_⟩
  filter_upwards [hWindow,eventually_ge_atTop (4 : ℝ)] with ℓ hℓ hLong
  let M : Set Point := {z | Shape z} ∩ closedStrip
  let Wide : Set Point := {z | |z.1| ≤ ℓ/2} ∩ closedStrip
  have hWide : M ⊆ Wide := by
    intro z hz
    have hZ : z.1 ∈ Ioo (-2 : ℝ) 2 := hz.1
    have hlo : -2 < z.1 := hZ.1
    have hhi : z.1 < 2 := hZ.2
    have hℓ₂ : 2 ≤ ℓ/2 := by linarith only [hLong]
    have hAbs : |z.1| ≤ ℓ/2 := abs_le.mpr
      ⟨(neg_le_neg hℓ₂).trans hlo.le,hhi.le.trans hℓ₂⟩
    exact ⟨hAbs,hz.2⟩
  let q (z : Point) : PairFeatures :=
    (roundGraphSpatialFeatureMap G φ u₀ T (z+(ℓ,0)),
      roundGraphSpatialFeatureMap G φ v₀ U (z-(ℓ,0)),pregluingCutoff z.1)
  let K := chordFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ ℓ
  let J := chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
  let N := chordSplicedCoordinate A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
  let P := chordFlowSplicedTube A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ
  have hShift₀ {z : Point} (hz : z ∈ closedStrip) : z+(ℓ,0) ∈ closedStrip := by
    change (z+(ℓ,0)).2 ∈ Width
    rwa [Prod.snd_add,add_zero]
  have hShift₁ {z : Point} (hz : z ∈ closedStrip) : z-(ℓ,0) ∈ closedStrip := by
    change (z-(ℓ,0)).2 ∈ Width
    rwa [Prod.snd_sub,sub_zero]
  have hq (z : Point) : q z =
      (a (stripParameter (z.1+ℓ),chordParameter z.2),
        b (stripParameter (z.1-ℓ),chordParameter z.2),pregluingCutoff z.1) := by
    simp only [q,roundGraphSpatialFeatureMap,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,add_zero,sub_zero]
    rfl
  have hWq (z : Point) (hz : z ∈ Wide) : q z ∈ W := by
    rw [hq]
    exact hℓ z.1 (chordParameter z.2) hz.1
  have hRead (z : Point) (hz : z ∈ Wide) (x : Fibre) :
      fiberDerivative F₀ ((q z).1,0) = (K z).1 ∧
      fiberDerivative F₁ ((q z).2.1,0) = (K z).2 ∧ FV (q z,x) = N z x := by
    have hB := (hValid _ (hWq _ hz)).1
    exact roundGraphCompactNeck_eq G φ u₀ v₀ T U A ψ S₀ S₁ h₀ h₁ eL eR ℓ z _ (hq z) hB.1 hB.2.1 x
  have hqD : ContDiffOn ℝ ∞ q closedStrip :=
    ((contDiffOn_roundGraphSpatialFeatureMap G φ u₀ T).comp
      (contDiff_id.add contDiff_const).contDiffOn (fun _ h ↦ hShift₀ h)).prodMk
      (((contDiffOn_roundGraphSpatialFeatureMap G φ v₀ U).comp
        (contDiff_id.sub contDiff_const).contDiffOn (fun _ h ↦ hShift₁ h)).prodMk
        ((contDiff_pregluingCutoff.comp contDiff_fst).contDiffOn))
  have hpr : MapsTo (Prod.fst : Point × Fibre → Point) (M ×ˢ ball 0 r) closedStrip :=
    fun p hp ↦ hp.1.2
  have hqAt : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ (q p.1,p.2)) (M ×ˢ ball 0 r) :=
    (hqD.comp contDiff_fst.contDiffOn hpr).prodMk contDiff_snd.contDiffOn
  have hqW : MapsTo (fun p : Point × Fibre ↦ (q p.1,p.2)) (M ×ˢ ball 0 r) (W ×ˢ ball 0 r₀) :=
    fun p hp ↦ ⟨hWq p.1 (hWide hp.1),hr' hp.2⟩
  have hNC : ContDiffOn ℝ ∞ (fun p : Point × Fibre ↦ N p.1 p.2) (M ×ˢ ball 0 r) :=
    (hDiff.comp hqAt hqW).congr (fun p hp ↦ (hRead p.1 (hWide hp.1) p.2).2.2.symm)
  have hJac (z : Point) (hz : z ∈ Wide) : compactChordSpliceJacobian F₀ F₁ eL eR (q z) = J z := by
    have hE := hRead z hz (0 : Fibre)
    have hβ : (q z).2.2 = pregluingCutoff z.1 := rfl
    change (q z).2.2 • ((fiberDerivative F₀ ((q z).1,0)).comp eL.toContinuousLinearMap) +
      (1-(q z).2.2) • ((fiberDerivative F₁ ((q z).2.1,0)).comp eR.toContinuousLinearMap) =
      pregluingCutoff z.1 • ((K z).1.comp eL.toContinuousLinearMap) +
        pregluingCutoff (-z.1) • ((K z).2.comp eR.toContinuousLinearMap)
    rw [hE.1,hE.2.1,hβ,JainFirst.StripGluing.cutoff_neg]
  have hJleft (z : Point) (hz : z.1 ≤ -1) :
      J z = (K z).1.comp eL.toContinuousLinearMap := by
    change pregluingCutoff z.1 • ((K z).1.comp eL.toContinuousLinearMap) +
      pregluingCutoff (-z.1) • ((K z).2.comp eR.toContinuousLinearMap) = _
    rw [pregluingCutoff_of_le_neg_one hz,pregluingCutoff_of_one_le (by linarith only [hz]),
      one_smul,zero_smul,add_zero]
  have hJright (z : Point) (hz : 1 ≤ z.1) :
      J z = (K z).2.comp eR.toContinuousLinearMap := by
    change pregluingCutoff z.1 • ((K z).1.comp eL.toContinuousLinearMap) +
      pregluingCutoff (-z.1) • ((K z).2.comp eR.toContinuousLinearMap) = _
    rw [pregluingCutoff_of_one_le hz,pregluingCutoff_of_le_neg_one (by linarith only [hz]),
      zero_smul,one_smul,zero_add]
  have hMid (z : Point) (hz : z ∈ Wide) (x : Fibre) (hx : x ∈ ball (0 : Fibre) r) :
    N z x ∈ ψ.target ∧ P (z,x) = chordFlowChartTube A ψ (z.2,N z x) ∧
    (fderiv ℝ (N z) x).IsInvertible := by
    have hB := (hValid _ (hWq _ hz)).1
    have hV := (hValid _ (hWq _ hz)).2.2 x (hr' hx)
    have hE := hRead z hz x
    have hJ := hJac z hz
    have hSharp₀ : (K z).1.IsInvertible := hE.1 ▸ hB.2.2.1
    have hSharp₁ : (K z).2.IsInvertible := hE.2.1 ▸ hB.2.2.2
    have hNr : N z x ∈ ball (0 : Fibre) rChart := by
      rw [← hE.2.2]
      exact hV.2.2.2.2.1
    refine ⟨hChart hNr,?_,?_⟩
    · apply chordFlowSplicedTube_eq_chart A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ x hz.2 hSharp₀ hSharp₁
      · intro h
        apply roundGraphChordSource_of_feature G φ A u₀ T S₀ h₀ ψ (hShift₀ hz.2)
        have hV₀ := hV.1
        change ((q z).1,(fiberDerivative F₀ ((q z).1,0)).inverse
          (compactChordSpliceJacobian F₀ F₁ eL eR (q z) x)) ∈ O₀ at hV₀
        rw [hE.1,hJ,hJleft z h,ContinuousLinearMap.comp_apply,
          clm_inverse_apply_apply_of_isInvertible hSharp₀] at hV₀
        exact hV₀
      · intro h
        apply roundGraphChordSource_of_feature G φ A v₀ U S₁ h₁ ψ (hShift₁ hz.2)
        have hV₁ := hV.2.1
        change ((q z).2.1,(fiberDerivative F₁ ((q z).2.1,0)).inverse
          (compactChordSpliceJacobian F₀ F₁ eL eR (q z) x)) ∈ O₁ at hV₁
        rw [hE.2.1,hJ,hJright z h,ContinuousLinearMap.comp_apply,
          clm_inverse_apply_apply_of_isInvertible hSharp₁] at hV₁
        exact hV₁
    · have hh := hasFDerivAt_fiberDerivative FV
        ((((hDiff (q z,x) ⟨hWq _ hz,hr' hx⟩).contDiffAt
          ((hW.prod isOpen_ball).mem_nhds ⟨hWq _ hz,hr' hx⟩))).differentiableAt (by simp))
      rw [funext fun y ↦ (hRead z hz y).2.2] at hh
      rw [hh.fderiv]
      exact hV.2.2.2.2.2.2
  have hJread (z : Point) (hz : z ∈ Wide) : J z = fiberDerivative FV (q z,0) := by
    have hqW' : q z ∈ W := hWq z hz
    have hK := (hValid _ hqW').1
    have hD₀ : DifferentiableAt ℝ F₀ ((q z).1,0) :=
      (((contDiffOn_roundGraphChordReadout G φ u₀ A ψ) _ hK.1).contDiffAt
        ((isOpen_roundGraphChordReadoutDomain G φ u₀ A ψ).mem_nhds hK.1)).differentiableAt (by simp)
    have hD₁ : DifferentiableAt ℝ F₁ ((q z).2.1,0) :=
      (((contDiffOn_roundGraphChordReadout G φ v₀ A ψ) _ hK.2.1).contDiffAt
        ((isOpen_roundGraphChordReadoutDomain G φ v₀ A ψ).mem_nhds hK.2.1)).differentiableAt (by simp)
    have hMem : (q z,(0 : Fibre)) ∈ W ×ˢ ball 0 r₀ := ⟨hqW',mem_ball_self hr₀⟩
    have hD : DifferentiableAt ℝ FV (q z,0) :=
      ((hDiff _ hMem).contDiffAt ((hW.prod isOpen_ball).mem_nhds hMem)).differentiableAt (by simp)
    exact (hJac z hz).symm.trans
      (fiberDerivative_compactChordSplice_eq_jacobian F₀ F₁ eL eR hD₀ hD₁ hD hK.2.2.1 hK.2.2.2).symm
  have hJD : ContDiffOn ℝ ∞ J Wide := by
    have hd : ContDiffOn ℝ ∞ (fiberDerivative FV) (W ×ˢ ball 0 r₀) :=
      (hDiff.fderiv_of_isOpen (hW.prod isOpen_ball) (by simp)).clm_comp
        (contDiffOn_const (c := ContinuousLinearMap.inr ℝ PairFeatures Fibre))
    exact (hd.comp ((hqD.mono inter_subset_right).prodMk contDiffOn_const)
      (fun z hz ↦ ⟨hWq z hz,mem_ball_self hr₀⟩)).congr (fun z hz ↦ hJread z hz)
  have hInj (z : Point) (hz : z ∈ M) : InjOn (N z) (ball 0 r) := by
    rw [← funext fun y ↦ (hRead z (hWide hz) y).2.2]
    exact ((hValid _ (hWq _ (hWide hz))).2.1).mono hr'
  obtain ⟨C,hCr,hCompact,hEq⟩ := exists_spatialStripTube_chordSplice
    A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ hδ hr heL heR hNC (fun z hz ↦ hMid z (hWide hz)) hInj
  have hFlow : chordFlow A = chordFlow (A₀) := by
    funext s t w
    unfold chordFlow chordVectorField
    rw [hA]
  have hUpper₀ : ψ.toOpenPartialHomeomorph.IsImage (chordFlow (A₀) 0 1 ⁻¹' L Y) (B true) := by
    rw [← hFlow]
    exact hUpper
  refine ⟨C,hCr,hCompact,hEq,fun z hz ↦ ?_,?_,?_,?_,?_⟩
  · rw [← spatialTube_zero_eq C z,hEq ⟨hz,mem_univ _⟩]
    exact chordFlowSplicedTube_zero A ψ S₀ S₁ u v (hσ) eL eR ℓ hMap₀ hMap₁ hz
  · intro z hz hWideZ x hx
    have hQ := hWq z ⟨hWideZ,hz⟩
    have hE := (hRead z ⟨hWideZ,hz⟩ x).2.2
    have hV := (hValid _ hQ).2.2 x (hr' hx)
    have hMid' := hMid z ⟨hWideZ,hz⟩ x hx
    have hNr : N z x ∈ ball (0 : Fibre) rChart := by
      rw [← hE]
      exact hV.2.2.2.2.1
    rw [hq] at hQ hE
    exact ⟨hQ,hE,hNr,
      (hEq ⟨hz,mem_univ _⟩).trans hMid'.2.1,hMid'.2.2⟩
  · refine ⟨hJD,?_⟩
    intro z hz hLong
    have hWs : z ∈ Wide := ⟨hLong,hz⟩
    have hJ := hJread z hWs
    have hInv := ((hValid _ (hWq z hWs)).2.2 0 (mem_ball_self hr₀)).2.2.2.2.2.2
    refine ⟨?_,?_⟩
    · rw [hq] at hJ
      exact hJ
    · rw [show chordSplicedFibreJacobian A (hσ).isNondegenerate ψ S₀ S₁ eL eR ℓ z = J z from rfl,hJ]
      exact hInv
  · intro side s hs
    let z : Point := (s,time side)
    have hz : z ∈ closedStrip := by cases side <;> norm_num [z,closedStrip]
    have hK := (hValid _ (hWq z ⟨hs,hz⟩)).1
    have hE := hRead z ⟨hs,hz⟩ (0 : Fibre)
    have hLeft := roundGraphChordJacobian_mem_plane G φ A hA u₀ T S₀ h₀ ψ B hLower hUpper₀
      side (s+ℓ) (by simpa only [q,z,Prod.mk_add_mk,add_zero] using hK.1)
      (by simpa only [q,z,Prod.mk_add_mk,add_zero] using hK.2.2.1)
    have hRight := roundGraphChordJacobian_mem_plane G φ A hA v₀ U S₁ h₁ ψ B hLower hUpper₀
      side (s-ℓ) (by simpa only [q,z,Prod.mk_sub_mk,sub_zero] using hK.2.1)
      (by simpa only [q,z,Prod.mk_sub_mk,sub_zero] using hK.2.2.2)
    change chordSplicedPlanes A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ side s =
      (B side).comap (J z).toLinearMap
    ext x
    change _ ↔ J z x ∈ B side
    by_cases hl : s ≤ -1
    · rw [chordSplicedPlanes,ite_eq_left hl,Submodule.mem_comap,hJleft z hl,
        ContinuousLinearMap.comp_apply,← hE.1]
      simpa only [q,z,Prod.mk_add_mk,add_zero,ContinuousLinearMap.coe_coe,ContinuousLinearEquiv.coe_coe,LinearEquiv.coe_coe,
        ContinuousLinearEquiv.coe_toLinearEquiv,F₀,u₀]
        using (hLeft (eL x)).symm
    · by_cases hr : 1 ≤ s
      · rw [chordSplicedPlanes,ite_eq_right hl,ite_eq_left hr,Submodule.mem_comap,hJright z hr,
          ContinuousLinearMap.comp_apply,← hE.2.1]
        simpa only [q,z,Prod.mk_sub_mk,sub_zero,ContinuousLinearMap.coe_coe,ContinuousLinearEquiv.coe_coe,LinearEquiv.coe_coe,
          ContinuousLinearEquiv.coe_toLinearEquiv,F₁,v₀]
          using (hRight (eR x)).symm
      · rw [chordSplicedPlanes,ite_eq_right hl,ite_eq_right hr]
        rfl
  · intro side s x hx hPlane
    have hz : (s,time side) ∈ closedStrip := by cases side <;> norm_num [closedStrip]
    rw [hEq ⟨hz,mem_univ _⟩]
    refine chordFlowSplicedTube_mem_boundary A (hσ).isNondegenerate ψ S₀ S₁ eL eR B ℓ
      (fun side ↦ Brane side) heL heR ?_ ?_ ?_ side s x hx hPlane ?_
    · intro side s y hy _
      rw [← S₀.compactTube_pullback (s,time side) y,h₀]
      have ht : chordParameter (time side) = if side then chordFinish else chordStart := by
        cases side <;> apply projIcc_of_mem
      rw [ht]
      simpa only [graphBranes_support,V2.decoratedLabels,Function.comp_apply] using roundGraphSpatialCompactTube_boundary G φ u₀ T side s y hy
    · intro side s y hy _
      rw [← S₁.compactTube_pullback (s,time side) y,h₁]
      have ht : chordParameter (time side) = if side then chordFinish else chordStart := by
        cases side <;> apply projIcc_of_mem
      rw [ht]
      simpa only [graphBranes_support,V2.decoratedLabels,Function.comp_apply] using roundGraphSpatialCompactTube_boundary G φ v₀ U side s y hy
    · intro side
      cases side
      · have hFlow₀ : chordFlow A 0 0 = id := funext (chordFlow_self A 0)
        simpa only [Bool.false_eq_true,ite_false,hFlow₀,preimage_id] using hLower
      · exact hUpper
    · intro hlo hhi
      let z : Point := (s,time side)
      have hs₂ : s ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith only [hlo],by linarith only [hhi]⟩
      have hM : z ∈ M := ⟨hs₂,hz⟩
      have hw := hWide hM
      have hB := (hValid _ (hWq _ hw)).1
      have hV := (hValid _ (hWq _ hw)).2.2 x (hr' hx)
      have hE := hRead z hw x
      have hJ := hJac z hw
      have hSharp₀ : (K z).1.IsInvertible := hE.1 ▸ hB.2.2.1
      have hSharp₁ : (K z).2.IsInvertible := hE.2.1 ▸ hB.2.2.2
      let y₀ := (K z).1.inverse (J z x)
      let y₁ := (K z).2.inverse (J z x)
      have hCL : compactChordSpliceLeft (roundGraphChordReadout G φ u₀ A ψ)
          (roundGraphChordReadout G φ v₀ A ψ) eL eR (q z,x) =
          (roundGraphSpatialFeatureMap G φ u₀ T (z+(ℓ,0)),y₀) := by
        change ((q z).1,(fiberDerivative F₀ ((q z).1,0)).inverse
          (compactChordSpliceJacobian F₀ F₁ eL eR (q z) x)) = _
        rw [hE.1,hJ]
      have hCR : compactChordSpliceRight (roundGraphChordReadout G φ u₀ A ψ)
          (roundGraphChordReadout G φ v₀ A ψ) eL eR (q z,x) =
          (roundGraphSpatialFeatureMap G φ v₀ U (z-(ℓ,0)),y₁) := by
        change ((q z).2.1,(fiberDerivative F₁ ((q z).2.1,0)).inverse
          (compactChordSpliceJacobian F₀ F₁ eL eR (q z) x)) = _
        rw [hE.2.1,hJ]
      refine ⟨hSharp₀,hSharp₁,?_,?_,?_,?_,?_,?_,(hMid _ hw _ hx).1⟩
      · have hSource : (roundGraphSpatialFeatureMap G φ u₀ T (s+ℓ,time side),0) ∈ O₀ := by
          simpa only [q,z,Prod.mk_add_mk,add_zero] using hB.1
        have hInv : (fiberDerivative F₀ (roundGraphSpatialFeatureMap G φ u₀ T (s+ℓ,time side),0)).IsInvertible := by
          simpa only [q,z,Prod.mk_add_mk,add_zero] using hB.2.2.1
        have hPlane₀ := roundGraphChordJacobian_mem_plane G φ A hA u₀ T S₀ h₀ ψ B hLower hUpper₀
          side (s+ℓ) hSource hInv
        rw [← hE.1]
        simpa only [q,z,Prod.mk_add_mk,add_zero] using hPlane₀
      · have hSource : (roundGraphSpatialFeatureMap G φ v₀ U (s-ℓ,time side),0) ∈ O₁ := by
          simpa only [q,z,Prod.mk_sub_mk,sub_zero] using hB.2.1
        have hInv : (fiberDerivative F₁ (roundGraphSpatialFeatureMap G φ v₀ U (s-ℓ,time side),0)).IsInvertible := by
          simpa only [q,z,Prod.mk_sub_mk,sub_zero] using hB.2.2.2
        have hPlane₁ := roundGraphChordJacobian_mem_plane G φ A hA v₀ U S₁ h₁ ψ B hLower hUpper₀
          side (s-ℓ) hSource hInv
        rw [← hE.2.1]
        simpa only [q,z,Prod.mk_sub_mk,sub_zero] using hPlane₁
      · have h := hV.2.2.1
        rw [hCL] at h
        exact h
      · have h := hV.2.2.2.1
        rw [hCR] at h
        exact h
      · have hy := hV.1
        rw [hCL] at hy
        have hs := roundGraphChordSource_of_feature G φ A u₀ T S₀ h₀ ψ (hShift₀ hz) y₀ hy
        simpa only [z,Prod.mk_add_mk,add_zero] using hs
      · have hy := hV.2.1
        rw [hCR] at hy
        have hs := roundGraphChordSource_of_feature G φ A v₀ U S₁ h₁ ψ (hShift₁ hz) y₁ hy
        simpa only [z,Prod.mk_sub_mk,sub_zero] using hs

end JainFirst.Floer.V4
