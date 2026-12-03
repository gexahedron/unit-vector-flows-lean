module

public import JainFirst.Pairwise.TrineSpatialCompactTubeFormula
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialPlanes

/-!
# The actual trine-product fibre chart in its native tuple model

Regrouping the indexed sphere factors is isometric for the native model
norms. The compact fibre inverse, curved boundary tangent planes and
finite-dimensional coordinate map are transferred without changing the map.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 TrineReindex NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

local notation "P" => (Fin 3 → UnitSphere)
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Indexed" => (Fin 3 → EuclideanSpace ℝ (Fin 2))
local notation "Fibre" => TrineArcFibre
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

/-- The native tuple model and the transport's indexed model have the same ordering. -/
def trineSpatialFibreEquiv : Fibre ≃L[ℝ] Indexed :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ ![v.1, v.2.1, v.2.2]
      invFun := fun w ↦ (w 0, (w 1, w 2))
      left_inv := fun _ ↦ rfl
      right_inv := fun w ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun v w ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun a v ↦ funext fun i ↦ by fin_cases i <;> rfl }

theorem norm_trineSpatialFibreEquiv (v : Fibre) : ‖trineSpatialFibreEquiv v‖ = ‖v‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonempty]
    intro i
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · change max ‖v.1‖ (max ‖v.2.1‖ ‖v.2.2‖) ≤ ‖trineSpatialFibreEquiv v‖
    exact max_le (norm_le_pi_norm (trineSpatialFibreEquiv v) 0)
      (max_le (norm_le_pi_norm (trineSpatialFibreEquiv v) 1) (norm_le_pi_norm (trineSpatialFibreEquiv v) 2))

/-- Actual differential of the tuple regrouping. -/
def trineSpatialTupleDerivative (x : P) : TangentSpace Iπ x ≃L[ℝ] TangentSpace I₃ (toTuple x) :=
  coordinateDiffeomorph.mfderivToContinuousLinearEquiv (by simp) x

private theorem trineSpatialTupleDerivative_apply (x : P) (v : TangentSpace Iπ x) :
    trineSpatialTupleDerivative x v = (v 0, (v 1, v 2)) := by
  have h := DFunLike.congr_fun
    (Diffeomorph.mfderivToContinuousLinearEquiv_coe coordinateDiffeomorph (by simp) (x := x)) v
  exact h.trans (toTuple_derivative x v)

private theorem norm_trineSpatialTupleDerivative (x : P) (v : TangentSpace Iπ x) :
    ‖tangentSpaceCastModel I₃ (toTuple x) (trineSpatialTupleDerivative x v)‖ =
      ‖tangentSpaceCastModel Iπ x v‖ := by
  let w : Fibre := trineSpatialTupleDerivative x v
  let v₀ : Indexed := v
  change ‖w‖ = ‖v₀‖
  have hw : w = (v 0, (v 1, v 2)) := trineSpatialTupleDerivative_apply x v
  rw [hw]
  have he : trineSpatialFibreEquiv (v 0, (v 1, v 2)) = v := by
    funext i
    fin_cases i <;> rfl
  exact (norm_trineSpatialFibreEquiv (v 0, (v 1, v 2))).symm.trans (congrArg norm he)

variable (f : C(Square, TrineProduct)) (T : StripProductTransport (trineSpatialIndexedMap f))

/-- The unstraightened central transport, regrouped into the native tuple model. -/
def trineSpatialCenterFrame (q : Square) : Fibre ≃L[ℝ] TangentSpace I₃ (f q) :=
  trineSpatialFibreEquiv.trans ((T.tangentFromModel q).trans
    ((trineSpatialTupleDerivative (trineSpatialIndexedMap f q)).trans (tangentSpaceCast I₃ _ (f q))))

theorem trineSpatialCenterFrame_toPi (q : Square) (v : Fibre) :
    mfderiv I₃ Iπ toPi (f q) (trineSpatialCenterFrame f T q v) =
      T.tangentFromModel q (trineSpatialFibreEquiv v) := by
  let w := T.tangentFromModel q (trineSpatialFibreEquiv v)
  rw [toPi_derivative]
  have he : (trineSpatialCenterFrame f T q v : Fibre) = (w 0, (w 1, w 2)) :=
    trineSpatialTupleDerivative_apply _ _
  rw [he]
  funext i
  fin_cases i <;> rfl

/-- The literal compactified family in the native tuple product. -/
def trineSpatialCompactTube (z : Square × Fibre) : TrineProduct :=
  toTuple (trineSpatialCompactIndexedTube f T (z.1, trineSpatialFibreEquiv z.2))

@[simp] theorem trineSpatialCompactTube_zero (q : Square) : trineSpatialCompactTube f T (q, 0) = f q := by
  rw [trineSpatialCompactTube, map_zero, trineSpatialCompactIndexedTube_zero, trineSpatialIndexedMap_apply,
    toTuple_toPi]

theorem continuous_trineSpatialCompactTube : Continuous (trineSpatialCompactTube f T) :=
  contMDiff_toTuple.continuous.comp ((continuous_trineSpatialCompactIndexedTube f T).comp
    (continuous_fst.prodMk (trineSpatialFibreEquiv.continuous.comp continuous_snd)))

theorem contMDiff_trineSpatialCompactTube_fibre (q : Square) :
    ContMDiff 𝓘(ℝ, Fibre) I₃ ∞ (fun v : Fibre ↦ trineSpatialCompactTube f T (q, v)) :=
  contMDiff_toTuple.comp ((contMDiff_trineSpatialCompactIndexedTube_fibre f T q).comp
    trineSpatialFibreEquiv.toContinuousLinearMap.contDiff.contMDiff)

theorem contMDiffOn_trineSpatialCompactTube_pullback
    (hf : ContMDiffOn 𝓘(ℝ, Point) I₃ ∞ (stripMap f) closedStrip) :
    ContMDiffOn 𝓘(ℝ, Point × Fibre) I₃ ∞
      (fun z : Point × Fibre ↦ trineSpatialCompactTube f T
        ((stripParameter z.1.1, chordParameter z.1.2), z.2)) (closedStrip ×ˢ (univ : Set Fibre)) := by
  let g (z : Point × Fibre) : Point × Indexed := (z.1, trineSpatialFibreEquiv z.2)
  have hg : ContDiff ℝ ∞ g := contDiff_fst.prodMk
    (trineSpatialFibreEquiv.toContinuousLinearMap.contDiff.comp contDiff_snd)
  let S : Set (Point × Fibre) := closedStrip ×ˢ univ
  have hg' : ContMDiffOn 𝓘(ℝ, Point × Fibre) 𝓘(ℝ, Point × Indexed) ∞ g S :=
    hg.contDiffOn.contMDiffOn
  have hmap : MapsTo g S (closedStrip ×ˢ (univ : Set Indexed)) := fun _ hz ↦ ⟨hz.1, mem_univ _⟩
  have h := (contMDiffOn_trineSpatialCompactIndexedTube_pullback f T hf).comp hg' hmap
  exact contMDiff_toTuple.comp_contMDiffOn h

/-- The uniform fibre chart in the exact model used by the native weighted completion. -/
theorem exists_trineSpatialCompactTube_radius :
    ∃ (r C : ℝ), 0 < r ∧ 0 < C ∧
      (∀ q : Square, InjOn (fun v ↦ trineSpatialCompactTube f T (q, v)) (ball 0 r)) ∧
      ∃ e : ∀ (q : Square) v, v ∈ ball (0 : Fibre) r →
        Fibre ≃L[ℝ] TangentSpace I₃ (trineSpatialCompactTube f T (q, v)),
        (∀ q v (hv : v ∈ ball 0 r), (e q v hv).toContinuousLinearMap =
          mfderiv 𝓘(ℝ, Fibre) I₃ (fun a ↦ trineSpatialCompactTube f T (q, a)) v) ∧
        ∀ q v (hv : v ∈ ball 0 r) (w : Fibre),
          ‖tangentSpaceCastModel I₃ (trineSpatialCompactTube f T (q, v)) (e q v hv w)‖ ≤ C * ‖w‖ ∧
          ‖w‖ ≤ C * ‖tangentSpaceCastModel I₃ (trineSpatialCompactTube f T (q, v)) (e q v hv w)‖ := by
  obtain ⟨r, C, hr, hC, hInj, e₀, he₀, hnorm⟩ := exists_trineSpatialCompactIndexedTube_radius f T
  have hball (v : Fibre) (hv : v ∈ ball 0 r) : trineSpatialFibreEquiv v ∈ ball 0 r := by
    simpa only [mem_ball, dist_zero_right, norm_trineSpatialFibreEquiv] using hv
  let x (q : Square) (v : Fibre) := trineSpatialCompactIndexedTube f T (q, trineSpatialFibreEquiv v)
  let e (q : Square) (v : Fibre) (hv : v ∈ ball 0 r) :
      Fibre ≃L[ℝ] TangentSpace I₃ (trineSpatialCompactTube f T (q, v)) :=
    trineSpatialFibreEquiv.trans ((e₀ q (trineSpatialFibreEquiv v) (hball v hv)).trans
      (trineSpatialTupleDerivative (x q v)))
  refine ⟨r, C, hr, hC, ?_, e, ?_, ?_⟩
  · intro q v hv w hw he
    exact trineSpatialFibreEquiv.injective ((hInj q) (hball v hv) (hball w hw)
      (coordinateDiffeomorph.injective he))
  · intro q v hv
    let L := trineSpatialFibreEquiv
    let K (a : Indexed) := trineSpatialCompactIndexedTube f T (q, a)
    have hK := (contMDiff_trineSpatialCompactIndexedTube_fibre f T q).mdifferentiableAt
      (by simp) (x := L v)
    have hL : MDifferentiableAt 𝓘(ℝ, Fibre) 𝓘(ℝ, Indexed) (L : Fibre → Indexed) v :=
      L.toContinuousLinearMap.differentiableAt.mdifferentiableAt
    have hKL : MDifferentiableAt 𝓘(ℝ, Fibre) Iπ (K ∘ L) v := hK.comp v hL
    have hdL : mfderiv 𝓘(ℝ, Fibre) 𝓘(ℝ, Indexed) (L : Fibre → Indexed) v = L.toContinuousLinearMap :=
      L.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mfderiv
    change (e q v hv).toContinuousLinearMap = mfderiv 𝓘(ℝ, Fibre) I₃ (toTuple ∘ K ∘ L) v
    rw [mfderiv_comp v (contMDiff_toTuple.mdifferentiableAt (by simp)) hKL,
      mfderiv_comp v hK hL, hdL, ← he₀]
    apply ContinuousLinearMap.ext
    intro w
    exact DFunLike.congr_fun (Diffeomorph.mfderivToContinuousLinearEquiv_coe
      coordinateDiffeomorph (by simp) (x := x q v)) _
  · intro q v hv w
    let z := e₀ q (trineSpatialFibreEquiv v) (hball v hv) (trineSpatialFibreEquiv w)
    have h := hnorm q (trineSpatialFibreEquiv v) (hball v hv) (trineSpatialFibreEquiv w)
    change ‖tangentSpaceCastModel Iπ (x q v) z‖ ≤ C * ‖trineSpatialFibreEquiv w‖ ∧
      ‖trineSpatialFibreEquiv w‖ ≤ C * ‖tangentSpaceCastModel Iπ (x q v) z‖ at h
    change ‖tangentSpaceCastModel I₃ (toTuple (x q v)) (trineSpatialTupleDerivative (x q v) z)‖ ≤ C * ‖w‖ ∧
      ‖w‖ ≤ C * ‖tangentSpaceCastModel I₃ (toTuple (x q v)) (trineSpatialTupleDerivative (x q v) z)‖
    simpa only [norm_trineSpatialTupleDerivative, norm_trineSpatialFibreEquiv] using h

/-- Literal compact square point on the requested side of the actual strip. -/
def trineSpatialEdge (side : Bool) (s : ℝ) : Square :=
  (stripParameter s, if side then chordFinish else chordStart)

variable (hEdge : ∀ side s, f (trineSpatialEdge side s) ∈ (trineArcBrane side).support)

/-- The genuine curved plane is the original transport pullback of the actual brane tangent. -/
def trineSpatialPlanes (side : Bool) (s : ℝ) : Submodule ℝ Fibre :=
  branePlaneInFrame (trineArcBrane side) (f (trineSpatialEdge side s)) (hEdge side s)
    (trineSpatialCenterFrame f T (trineSpatialEdge side s))

theorem trineSpatialPlanes_mem (side : Bool) (s : ℝ) (v : Fibre) :
    v ∈ trineSpatialPlanes f T hEdge side s ↔ (trineArcBrane side).TangentAt
      (f (trineSpatialEdge side s)) (trineSpatialCenterFrame f T (trineSpatialEdge side s) v) :=
  branePlaneInFrame_mem _ _ _ _ (trineArcBrane_isSmoothEmbedding side).isEmbedding.injective v

theorem trineSpatialPlanes_finrank (side : Bool) (s : ℝ) :
    Module.finrank ℝ (trineSpatialPlanes f T hEdge side s) = 3 := by
  let := trineArcBrane_isManifold side
  exact (branePlaneInFrame_finrank _ _ _ _ (trineArcBrane_isSmoothEmbedding side).isImmersion).trans
    (trineArcBrane_finrank side)

/-- The nonlinear fibre chart preserves the literal lower and upper labels, on the
whole pulled-back boundary plane, before any restriction to its uniform ball. -/
theorem trineSpatialCompactTube_boundary (side : Bool) (s : ℝ) (v : Fibre)
    (hv : v ∈ trineSpatialPlanes f T hEdge side s) :
    trineSpatialCompactTube f T (trineSpatialEdge side s, v) ∈
      stripLabels globalTrine globalEquators side := by
  let q := trineSpatialEdge side s
  have ht := (trineSpatialPlanes_mem f T hEdge side s v).1 hv
  have hx : f q ∈ stripLabels globalTrine globalEquators side := by
    simpa only [trineArcBrane_support] using hEdge side s
  have h := trineSpatialRawTube_boundary side (f q) (trineSpatialCenterFrame f T q v) hx ht
  rw [trineSpatialCenterFrame_toPi] at h
  have hq : (q.2 : ℝ) = if side then 1 else 0 := by cases side <;> rfl
  rw [trineSpatialCompactTube, trineSpatialCompactIndexedTube, hq, trineSpatialDirection_eq_native]
  exact h

end JainFirst.Pairwise.TrineAmbient
