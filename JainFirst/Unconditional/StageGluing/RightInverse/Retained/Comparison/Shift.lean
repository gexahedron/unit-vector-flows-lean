module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison.Alignment
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialPlanes
import all JainFirst.Floer.V4.PairExistence.StripProductTransport

/-!
# Package B, part 2: compact tubes, tube germs and trace planes on a shifted region

Under `ShiftedOn T Tu Ω c K` with common axes:

* `ShiftedOn.compactTube`: the canonical compact tubes agree, `CT_m((s,t), x) = CT_u((s+c,t), e x)`
  for `s ∈ Ω`, with `e` the alignment;
* `ShiftedOn.tube_eventuallyEq`: hence any two spatial tubes with these compact tubes satisfy
  `C.tube =ᶠ (p ↦ S.tube (p.1 + (c,0), e p.2))` near every point over an open subregion (the
  hypothesis of `pairCoefficients_horizontalShift` / `spatialCentreJet_conjugates_on_exterior`);
* `ShiftedOn.planes_iff`: the moving trace planes correspond exactly,
  `v ∈ planes_u side (s + c) ↔ e⁻¹ v ∈ planes_m side s`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- Brane tangency depends only on the point and the vector (read in the model fibre). -/
theorem braneTangentAt_congr {E : Type} [Fintype E]
    (B : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    {x y : Dart E → UnitSphere} (hxy : x = y) {v w : Dart E → EuclideanSpace ℝ (Fin 2)}
    (hvw : v = w) : B.TangentAt x v ↔ B.TangentAt y w := by
  subst hxy
  subst hvw
  rfl

/-- The differential of a diffeomorphism, read in the model fibre, depends only on the point and
the vector. -/
theorem mfderivToContinuousLinearEquiv_congr {E : Type} [Fintype E] {n : WithTop ℕ∞}
    (Φ : Diffeomorph (sphereProductModel (Dart E)) (sphereProductModel (Dart E))
      (Dart E → UnitSphere) (Dart E → UnitSphere) n) (hn : n ≠ 0)
    {x y : Dart E → UnitSphere} (hxy : x = y) {v w : Dart E → EuclideanSpace ℝ (Fin 2)}
    (hvw : v = w) :
    @Eq (Dart E → EuclideanSpace ℝ (Fin 2)) (Φ.mfderivToContinuousLinearEquiv hn x v)
      (Φ.mfderivToContinuousLinearEquiv hn y w) := by
  subst hxy
  subst hvw
  rfl

namespace ShiftedOn

/-- **The compact tubes agree on the region.** -/
theorem compactTube {V E : Type} [Fintype E] {G : Graph V E} (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {stage : Finset E} {a : Dart E → Vec3} {m u : MixedStageCompatibleCoreMap G stage}
    {T : StripProductTransport (m.straightened a)} {Tu : StripProductTransport (u.straightened a)}
    {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ} (h : ShiftedOn T Tu Ω c K)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) {s : ℝ} (hs : s ∈ Ω) (t : ChordInterval)
    (x : Dart E → EuclideanSpace ℝ (Fin 2)) :
    mixedStageCompatibleCoreSpatialCompactTube G φ a m T ((stripParameter s, t), x) =
      mixedStageCompatibleCoreSpatialCompactTube G φ a u Tu
        ((stripParameter (s + c), t), h.align s₀ x) := by
  have hM : T.matrixMap (stripParameter s, t) =
      fun d ↦ Tu.matrixMap (stripParameter (s + c), t) d * K d :=
    funext fun d ↦ h.matrix_eq s hs t d
  change mixedStageRawTube G φ a t (m.straightened a (stripParameter s, t))
      (mixedStageCompatibleCoreSpatialDirection G a m (T.matrixMap (stripParameter s, t)) x) =
    mixedStageRawTube G φ a t (u.straightened a (stripParameter (s + c), t))
      (mixedStageCompatibleCoreSpatialDirection G a u (Tu.matrixMap (stripParameter (s + c), t))
        (h.align s₀ x))
  rw [hM, h.direction hs₀ (Tu.matrixMap (stripParameter (s + c), t)), h.map_eq s hs t]

/-- **Tube germs.** Two spatial tubes with the canonical compact tubes of the two shifted cores are
related by the shift and the alignment near every point over an open subregion. -/
theorem tube_eventuallyEq {V E : Type} [Fintype E] {G : Graph V E}
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {stage : Finset E} {a : Dart E → Vec3} {m u : MixedStageCompatibleCoreMap G stage}
    {T : StripProductTransport (m.straightened a)} {Tu : StripProductTransport (u.straightened a)}
    {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ} (h : ShiftedOn T Tu Ω c K)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) {Ω' : Set ℝ} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) {δ : ℝ}
    {Pl Pl' : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
    (C : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ Pl)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ Pl')
    (hC : C.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a m T)
    (hS : S.compactTube = mixedStageCompatibleCoreSpatialCompactTube G φ a u Tu)
    {z : ℝ × ℝ} (hz : z.1 ∈ Ω') (x : Dart E → EuclideanSpace ℝ (Fin 2)) :
    C.tube =ᶠ[𝓝 (z, x)] fun p ↦ S.tube (p.1 + (c, 0), h.align s₀ p.2) := by
  have hO : {p : (ℝ × ℝ) × (Dart E → EuclideanSpace ℝ (Fin 2)) | p.1.1 ∈ Ω'} ∈ 𝓝 (z, x) :=
    (hΩ'.preimage (continuous_fst.comp continuous_fst)).mem_nhds hz
  filter_upwards [hO] with p hp
  obtain ⟨w, v⟩ := p
  change C.tube (w, v) = S.tube (w + (c, 0), h.align s₀ v)
  have hw : w.1 ∈ Ω := hsub hp
  rw [← C.compactTube_pullback w v, ← S.compactTube_pullback (w + (c, 0)) (h.align s₀ v), hC, hS]
  have h₁ : (w + (c, 0)).1 = w.1 + c := rfl
  have h₂ : (w + (c, 0)).2 = w.2 := add_zero w.2
  rw [h₁, h₂]
  exact h.compactTube φ hs₀ hw (chordParameter w.2) v

/-- The boundary points of the two cores correspond. -/
theorem edgePoint {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {stage : Finset E} {a : Dart E → Vec3} {m u : MixedStageCompatibleCoreMap G stage}
    {T : StripProductTransport (m.straightened a)} {Tu : StripProductTransport (u.straightened a)}
    {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ} (h : ShiftedOn T Tu Ω c K)
    {s : ℝ} (hs : s ∈ Ω) (side : Bool) :
    mixedStageCompatibleCoreSpatialEdgePoint G a m side s =
      mixedStageCompatibleCoreSpatialEdgePoint G a u side (s + c) := by
  cases side
  · exact h.map_eq s hs chordStart
  · change TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (a d) 1)
        (m.straightened a (stripParameter s, chordFinish)) =
      TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (a d) 1)
        (u.straightened a (stripParameter (s + c), chordFinish))
    rw [h.map_eq s hs chordFinish]

/-- The boundary frames of the two cores correspond through the alignment. -/
theorem edgeFrame {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {stage : Finset E} {a : Dart E → Vec3} {m u : MixedStageCompatibleCoreMap G stage}
    {T : StripProductTransport (m.straightened a)} {Tu : StripProductTransport (u.straightened a)}
    {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ} (h : ShiftedOn T Tu Ω c K)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) {s : ℝ} (hs : s ∈ Ω) (side : Bool)
    (w : Dart E → EuclideanSpace ℝ (Fin 2)) :
    @Eq (Dart E → EuclideanSpace ℝ (Fin 2))
      (mixedStageCompatibleCoreSpatialEdgeFrame G a m T side s w)
      (mixedStageCompatibleCoreSpatialEdgeFrame G a u Tu side (s + c) (h.align s₀ w)) := by
  cases side
  · exact h.tangentFromModel hs₀ hs chordStart w
  · change @Eq (Dart E → EuclideanSpace ℝ (Fin 2))
      ((TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (a d) 1)).mfderivToContinuousLinearEquiv
        (by simp) (m.straightened a (stripParameter s, chordFinish))
        (T.tangentFromModel (stripParameter s, chordFinish) w))
      ((TiltedTorus.productRotation (fun d ↦ sphereHeightRotation (a d) 1)).mfderivToContinuousLinearEquiv
        (by simp) (u.straightened a (stripParameter (s + c), chordFinish))
        (Tu.tangentFromModel (stripParameter (s + c), chordFinish) (h.align s₀ w)))
    exact mfderivToContinuousLinearEquiv_congr _ _ (h.map_eq s hs chordFinish)
      (h.tangentFromModel hs₀ hs chordFinish w)

/-- **The trace planes correspond.** -/
theorem planes_iff {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {stage : Finset E} {a : Dart E → Vec3} {m u : MixedStageCompatibleCoreMap G stage}
    {T : StripProductTransport (m.straightened a)} {Tu : StripProductTransport (u.straightened a)}
    {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ} (h : ShiftedOn T Tu Ω c K)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) {s : ℝ} (hs : s ∈ Ω) (side : Bool)
    (v : Dart E → EuclideanSpace ℝ (Fin 2)) :
    v ∈ mixedStageCompatibleCoreSpatialPlanes G φ a u Tu side (s + c) ↔
      (h.align s₀).symm v ∈ mixedStageCompatibleCoreSpatialPlanes G φ a m T side s := by
  rw [mixedStageCompatibleCoreSpatialPlanes_mem, mixedStageCompatibleCoreSpatialPlanes_mem]
  have hF := h.edgeFrame hs₀ hs side ((h.align s₀).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at hF
  exact braneTangentAt_congr _ (h.edgePoint hs side).symm hF.symm

/-- The alignment maps the restored planes into the model planes. -/
theorem mapsTo_planes {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {stage : Finset E} {a : Dart E → Vec3} {m u : MixedStageCompatibleCoreMap G stage}
    {T : StripProductTransport (m.straightened a)} {Tu : StripProductTransport (u.straightened a)}
    {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ} (h : ShiftedOn T Tu Ω c K)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) {s : ℝ} (hs : s ∈ Ω) (side : Bool) :
    MapsTo (h.align s₀) (mixedStageCompatibleCoreSpatialPlanes G φ a m T side s)
      (mixedStageCompatibleCoreSpatialPlanes G φ a u Tu side (s + c)) := fun w hw ↦
  (h.planes_iff φ hs₀ hs side (h.align s₀ w)).2 (by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hw)

/-- The inverse alignment maps the model planes into the restored planes. -/
theorem mapsTo_planes_symm {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {stage : Finset E} {a : Dart E → Vec3} {m u : MixedStageCompatibleCoreMap G stage}
    {T : StripProductTransport (m.straightened a)} {Tu : StripProductTransport (u.straightened a)}
    {Ω : Set ℝ} {c : ℝ} {K : Dart E → Matrix (Fin 3) (Fin 3) ℝ} (h : ShiftedOn T Tu Ω c K)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ω) {s : ℝ} (hs : s ∈ Ω) (side : Bool) :
    MapsTo (h.align s₀).symm (mixedStageCompatibleCoreSpatialPlanes G φ a u Tu side (s + c))
      (mixedStageCompatibleCoreSpatialPlanes G φ a m T side s) := fun v hv ↦
  (h.planes_iff φ hs₀ hs side v).1 hv

end ShiftedOn

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Comparison
