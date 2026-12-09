module

public import JainFirst.Pairwise.TrineConstantTailResidual
public import JainFirst.Pairwise.TrineArcComplexCoordinates
public import JainFirst.Floer.StripEndTopology
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
public import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import all JainFirst.Pairwise.TrineConstantTube
import all JainFirst.Floer.StripDomain
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Native constant-chord end coordinates from compactification alone.

The inverse chart is defined on the actual ambient manifold. Every compactified
map with the named constant end eventually lies in its target, has a smooth
coordinate lift on the closed half-strip, and converges uniformly to zero in
these coordinates. No decay rate or weighted membership is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Fibre" => TrineArcFibre
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IS" => 𝓘(ℝ, Space)
local notation "IP" => 𝓘(ℝ, ℝ × ℝ)
local notation "K" => trineArcCoordinates

/-- The actual inverse native chart, centered at the chosen constant chord. -/
def trineConstantEndCoordinates (other input : Bool) (p : TrineProduct) : Fibre :=
  trineArcCoordinates.symm
    ((trineArcChart other false).symm p - trineArcAxis (trineConstantAngle input))

/-- Global affine centering, with its literal inverse translation. -/
def trineConstantCentering (input : Bool) :
    Space ≃ₘ^∞⟮IS, 𝓘(ℝ, Fibre)⟯ Fibre where
  toFun z := trineArcCoordinates.symm (z - trineArcAxis (trineConstantAngle input))
  invFun v := trineArcAxis (trineConstantAngle input) + trineArcCoordinates v
  left_inv z := by
    change trineArcAxis (trineConstantAngle input) +
      K (trineArcCoordinates.symm (z - trineArcAxis (trineConstantAngle input))) = z
    rw [trineArcCoordinates.apply_symm_apply]
    abel
  right_inv v := by
    change trineArcCoordinates.symm
      (trineArcAxis (trineConstantAngle input) + K v - trineArcAxis (trineConstantAngle input)) = v
    rw [add_sub_cancel_left, trineArcCoordinates.symm_apply_apply]
  contMDiff_toFun :=
    (trineArcCoordinates.symm.toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const)).contMDiff
  contMDiff_invFun :=
    (contDiff_const.add trineArcCoordinates.toContinuousLinearMap.contDiff).contMDiff

/-- The actual centered partial diffeomorphism used for native chart transport. -/
def trineConstantEndChart (other input : Bool) :
    PartialDiffeomorph I₃ 𝓘(ℝ, Fibre) TrineProduct Fibre ∞ :=
  (trineArcChart other false).symm.trans (trineConstantCentering input).toPartialDiffeomorph

@[simp] theorem trineConstantEndChart_source (other input : Bool) :
    (trineConstantEndChart other input).source = (trineArcChart other false).target := by
  rw [trineConstantEndChart, PartialDiffeomorph.trans_source]
  change (trineArcChart other false).target ∩
    (trineArcChart other false).symm ⁻¹' (univ : Set Space) = _
  simp

@[simp] theorem trineConstantEndChart_apply (other input : Bool) (p : TrineProduct) :
    trineConstantEndChart other input p = trineConstantEndCoordinates other input p := by
  simp only [trineConstantEndChart, PartialDiffeomorph.trans_toPartialEquiv] ; rfl

/-- The inverse of the centered chart is exactly the sphere-valued tube map. -/
@[simp] theorem trineConstantEndChart_symm_apply (other input : Bool) (v : Fibre) :
    (trineConstantEndChart other input).symm v =
      trineArcChart other false (trineConstantTranslation input v) := by
  simp only [trineConstantEndChart, PartialDiffeomorph.symm_toPartialEquiv,
    PartialDiffeomorph.trans_toPartialEquiv] ; rfl

theorem trineConstantEndPoint_mem_target (other input : Bool) :
    globalArcEndPoint other input ∈ (trineArcChart other false).target := by
  have hx := trineArcAxis_mem_chart other false (trineConstantAngle_mem input)
  have he : trineArcChart other false (trineArcAxis (trineConstantAngle input)) =
      globalArcEndPoint other input :=
    trineArcChart_apply_coe other false (axisPoint (trineConstantAngle input))
  exact he ▸ (trineArcChart other false).map_source hx

@[simp] theorem trineConstantEndCoordinates_at_chord (other input : Bool) :
    trineConstantEndCoordinates other input (globalArcEndPoint other input) = 0 := by
  have hx := trineArcAxis_mem_chart other false (trineConstantAngle_mem input)
  have he : trineArcChart other false (trineArcAxis (trineConstantAngle input)) =
      globalArcEndPoint other input :=
    trineArcChart_apply_coe other false (axisPoint (trineConstantAngle input))
  unfold trineConstantEndCoordinates
  rw [← he, PartialDiffeomorph.symm_toPartialEquiv,
    (trineArcChart other false).toPartialEquiv.left_inv hx, sub_self, map_zero]

theorem trineConstantEndPoint_mem_chart_source (other input : Bool) :
    globalArcEndPoint other input ∈ (trineConstantEndChart other input).source := by
  rw [trineConstantEndChart_source]
  exact trineConstantEndPoint_mem_target other input

@[simp] theorem trineConstantEndChart_at_chord (other input : Bool) :
    trineConstantEndChart other input (globalArcEndPoint other input) = 0 := by
  rw [trineConstantEndChart_apply, trineConstantEndCoordinates_at_chord]

/-- Translating the centered coordinates recovers the actual inverse chart. -/
theorem trineConstantEndCoordinates_translation (other input : Bool) (p : TrineProduct) :
    trineConstantTranslation input (trineConstantEndCoordinates other input p) =
      (trineArcChart other false).symm p := by
  simp only [trineConstantTranslation, trineConstantEndCoordinates,
    trineArcCoordinates.apply_symm_apply]
  abel

/-- Inside the actual target, the coordinate lift reads back the original point. -/
theorem trineConstantEndCoordinates_readback (other input : Bool) (p : TrineProduct)
    (hp : p ∈ (trineArcChart other false).target) :
    trineArcChart other false
      (trineConstantTranslation input (trineConstantEndCoordinates other input p)) = p := by
  rw [trineConstantEndCoordinates_translation]
  exact (trineArcChart other false).toPartialEquiv.right_inv hp

/-- The centered inverse is smooth on the actual open chart target. -/
theorem contMDiffOn_trineConstantEndCoordinates (other input : Bool) :
    ContMDiffOn I₃ 𝓘(ℝ, Fibre) ∞ (trineConstantEndCoordinates other input)
      (trineArcChart other false).target := by
  have h := (trineArcChart other false).symm.contMDiffOn.sub
    (contMDiffOn_const : ContMDiffOn I₃ IS ∞
      (fun _ : TrineProduct ↦ trineArcAxis (trineConstantAngle input))
      (trineArcChart other false).target)
  exact trineArcCoordinates.symm.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn h

/-- Open target neighborhood with a specified coordinate radius. -/
def trineConstantEndNeighborhood (other input : Bool) (r : ℝ) : Set TrineProduct :=
  (trineArcChart other false).target ∩
    trineConstantEndCoordinates other input ⁻¹' ball (0 : Fibre) r

theorem isOpen_trineConstantEndNeighborhood (other input : Bool) (r : ℝ) :
    IsOpen (trineConstantEndNeighborhood other input r) :=
  (contMDiffOn_trineConstantEndCoordinates other input).continuousOn.isOpen_inter_preimage
    (trineArcChart other false).open_target isOpen_ball

theorem trineConstantEndPoint_mem_neighborhood (other input : Bool) {r : ℝ} (hr : 0 < r) :
    globalArcEndPoint other input ∈ trineConstantEndNeighborhood other input r := by
  refine ⟨trineConstantEndPoint_mem_target other input, ?_⟩
  change trineConstantEndCoordinates other input (globalArcEndPoint other input) ∈ ball (0 : Fibre) r
  simpa only [trineConstantEndCoordinates_at_chord, mem_ball, dist_self] using hr

/-- A compactified map with the named constant end eventually lies in every
chosen coordinate ball, uniformly on the full transverse closed interval. -/
theorem exists_trineConstantEndCoordinates_tail (other input out : Bool)
    (u : C(Square, TrineProduct))
    (hEnd : ∀ t, u (if out then chordStart else chordFinish, t) = globalArcEndPoint other input)
    {r : ℝ} (hr : 0 < r) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ s t, t ∈ Icc (0 : ℝ) 1 →
      (if out then s ≤ -R else R ≤ s) →
      stripMap u (s, t) ∈ (trineArcChart other false).target ∧
        trineConstantEndCoordinates other input (stripMap u (s, t)) ∈ ball (0 : Fibre) r := by
  let q : ChordInterval := if out then chordStart else chordFinish
  let C := chordParameter '' Icc (0 : ℝ) 1
  let U := trineConstantEndNeighborhood other input r
  have hC : IsCompact C := isCompact_Icc.image continuous_projIcc
  have hU : IsOpen U := isOpen_trineConstantEndNeighborhood other input r
  have hqC : ({q} : Set ChordInterval) ×ˢ C ⊆ u ⁻¹' U := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    obtain rfl := mem_singleton_iff.mp ha
    obtain ⟨t, ht, rfl⟩ := hb
    change u (q, chordParameter t) ∈ U
    rw [hEnd]
    exact trineConstantEndPoint_mem_neighborhood other input hr
  obtain ⟨V, W, hV, _, hqV, hCW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hC (hU.preimage u.continuous) hqC
  have hVq : V ∈ 𝓝 q := hV.mem_nhds (hqV (mem_singleton q))
  cases out
  · obtain ⟨a, ha⟩ := eventually_atTop.1 (stripParameter_tendsto_atTop.eventually hVq)
    refine ⟨max 0 a, le_max_left _ _, ?_⟩
    intro s t ht hs
    exact hVW ⟨ha s ((le_max_right 0 a).trans hs), hCW (mem_image_of_mem _ ht)⟩
  · obtain ⟨a, ha⟩ := eventually_atBot.1 (stripParameter_tendsto_atBot.eventually hVq)
    refine ⟨max 0 (-a), le_max_left _ _, ?_⟩
    intro s t ht hs
    have ha' : -(max 0 (-a)) ≤ a := by
      simpa only [neg_neg] using neg_le_neg (le_max_right 0 (-a))
    exact hVW ⟨ha s (hs.trans ha'), hCW (mem_image_of_mem _ ht)⟩

/-- Uniform convergence to zero is a consequence of native compactification,
not an assumed analytic decay statement. -/
theorem trineConstantEndCoordinates_tendstoUniformlyOn (other input out : Bool)
    (u : C(Square, TrineProduct))
    (hEnd : ∀ t, u (if out then chordStart else chordFinish, t) = globalArcEndPoint other input) :
    TendstoUniformlyOn (fun s t ↦ trineConstantEndCoordinates other input (stripMap u (s, t)))
      (fun _ ↦ 0) (if out then atBot else atTop) (Icc (0 : ℝ) 1) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro r hr
  obtain ⟨R, hR, htail⟩ := exists_trineConstantEndCoordinates_tail other input out u hEnd hr
  cases out
  · filter_upwards [eventually_ge_atTop R] with s hs
    intro t ht
    have h := (htail s t ht hs).2
    simpa only [mem_ball, dist_zero_right, dist_zero_left] using h
  · filter_upwards [eventually_le_atBot (-R)] with s hs
    intro t ht
    have h := (htail s t ht hs).2
    simpa only [mem_ball, dist_zero_right, dist_zero_left] using h

/-- The chosen open half-strip, used to retain all boundary points in the
smooth coordinate statements. -/
def trineConstantEndTail (out : Bool) (R : ℝ) : Set Point :=
  {w | if out then w.1 < -R else R < w.1}

theorem isOpen_trineConstantEndTail (out : Bool) (R : ℝ) :
    IsOpen (trineConstantEndTail out R) := by
  cases out <;> exact isOpen_lt (by fun_prop) (by fun_prop)

/-- On an open closed-strip tail, the inverse chart is a genuine smooth lift
of the actual native map and lies in the prescribed coordinate ball. -/
theorem exists_trineConstantEndCoordinates_smooth_tail (other input out : Bool)
    (u : C(Square, TrineProduct))
    (hs : ContMDiffOn IP I₃ ∞ (stripMap u) Floer.closedStrip)
    (hEnd : ∀ t, u (if out then chordStart else chordFinish, t) = globalArcEndPoint other input)
    {r : ℝ} (hr : 0 < r) :
    ∃ R : ℝ, 0 ≤ R ∧
      let U := trineConstantEndTail out R ∩ Floer.closedStrip
      let ξ := fun w ↦ trineConstantEndCoordinates other input (stripMap u w)
      ContDiffOn ℝ ∞ ξ U ∧ EqOn (stripMap u) (trineConstantTailMap other input ξ) U ∧
        ∀ w ∈ U, ξ w ∈ ball (0 : Fibre) r := by
  obtain ⟨R, hR, htail⟩ := exists_trineConstantEndCoordinates_tail other input out u hEnd hr
  refine ⟨R, hR, ?_⟩
  intro U ξ
  have hmaps : MapsTo (stripMap u) U (trineArcChart other false).target := by
    intro w hw
    have hside : if out then w.1 ≤ -R else R ≤ w.1 := by
      cases out <;> exact hw.1.le
    exact (htail w.1 w.2 hw.2 hside).1
  have hcoord := (contMDiffOn_trineConstantEndCoordinates other input).comp
    (hs.mono inter_subset_right) hmaps
  refine ⟨hcoord.contDiffOn, ?_, ?_⟩
  · intro w hw
    exact (trineConstantEndCoordinates_readback other input (stripMap u w) (hmaps hw)).symm
  · intro w hw
    have hside : if out then w.1 ≤ -R else R ≤ w.1 := by
      cases out <;> exact hw.1.le
    exact (htail w.1 w.2 hw.2 hside).2

/-- Actual membership in either native boundary label gives exactly its fixed
coordinate plane, with no derivative or weighted-membership hypothesis. -/
theorem trineConstantEndCoordinates_mem_planes (other input side : Bool) (s : ℝ)
    (p : TrineProduct) (hp : p ∈ (trineArcChart other false).target)
    (hball : trineConstantEndCoordinates other input p ∈
      ball (0 : Fibre) (trineArcRadius other false)) :
    trineConstantEndCoordinates other input p ∈ trineArcPlanes side s ↔
      p ∈ stripLabels globalTrine globalEquators side := by
  have h := trineConstantSpatialStripTube_tube_mem_stripLabels_iff
    other input 0 le_rfl side s hball
  rw [trineConstantSpatialStripTube_tube_apply,
    trineConstantEndCoordinates_readback other input p hp] at h
  exact h.symm

/-- In complex coordinates the tangent boundary is real on both sides; the
two normal boundaries are real below and imaginary above. -/
theorem trineConstantEndCoordinates_boundary_complex (other input side : Bool) (s : ℝ)
    (p : TrineProduct) (hp : p ∈ (trineArcChart other false).target)
    (hball : trineConstantEndCoordinates other input p ∈
      ball (0 : Fibre) (trineArcRadius other false))
    (hlabel : p ∈ stripLabels globalTrine globalEquators side) (i : Fin 3) :
    if side then
      (if i = 0 then (trineArcComplexCoordinates (trineConstantEndCoordinates other input p) i).im = 0
        else (trineArcComplexCoordinates (trineConstantEndCoordinates other input p) i).re = 0)
    else (trineArcComplexCoordinates (trineConstantEndCoordinates other input p) i).im = 0 := by
  have hplane := (trineConstantEndCoordinates_mem_planes other input side s p hp hball).2 hlabel
  have hcomplex := (trineArcComplexCoordinates_mem_planes side s
    (trineConstantEndCoordinates other input p)).2 hplane
  change ∀ j ∈ (univ : Set (Fin 3)),
    trineArcComplexCoordinates (trineConstantEndCoordinates other input p) j ∈
      trineArcScalarPlanes j side s at hcomplex
  have hi := hcomplex i (mem_univ i)
  cases side
  · exact (trineArcScalarPlanes_false_mem i s _).1 hi
  · exact (trineArcScalarPlanes_true_mem i s _).1 hi

end JainFirst.Pairwise.TrineAmbient
