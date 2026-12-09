module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz.CompactClass
public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
public import JainFirst.Floer.V4.PairExistence.CompactRoundProductFiber
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.V4.PairExistence.StripProductTransport
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Uniform constants on the frame class (package N0c, part 1)

The frame class `frameClass Λ` (`Nonlinear/Lipschitz/Center.lean`) is compact and its centres lie in
the open parametric coefficient domain with injective vertical derivative. Hence (generalized tube
lemma and `exists_compact_fiberDerivative_radius`) there are one open neighbourhood `U` of the class,
one fibre radius `r` and one constant `C`, depending only on the graph, the axes and `Λ`, such that
`U × ball 0 r` lies in the parametric domain and the parametric ambient tube is injective with
two-sided derivative bounds on `ball 0 r` over the value features of the class.

For a compatible core `u`, a rotation transport `T` and a jet bound `Λ` on the closed strip, the true
jet at every point of the plane lies in the class (no hypothesis on the compactified tails is used:
the tube fields are read only at points `(stripParameter s, chordParameter t)` of the plane, and the
value features there are those of the clamped point `(s, chordParameter t)` of the closed strip).
So the actual compact tube of the core has injectivity radius `r` and an inverse fibre frame with
constant `C`, at every point of the plane.
-/

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

/-! ## A fibre chart from given bounds, on any index type -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Frames.Sections

open JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

/-- Copy of the second half of `exists_compact_roundProduct_fiberChart` with the injectivity and
derivative bounds supplied for every index (no compactness of the index set). -/
theorem roundProduct_fiberChart_of_bounds {D Z Q : Type} [Fintype D] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (feature : Q → Z) (F : Z × (D → EuclideanSpace ℝ (Fin 2)) → (D → Vec3))
    (hF : ContDiff ℝ ∞ F) (tube : Q × (D → EuclideanSpace ℝ (Fin 2)) → (D → UnitSphere))
    (hf : ∀ q : Q, ContMDiff 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2)) (sphereProductModel D) ∞
      (fun v ↦ tube (q, v)))
    (he : ∀ q, (fun a ↦ F (feature q, a)) = sphereProductInclusion D ∘ (fun a ↦ tube (q, a)))
    {r C : ℝ} (hquant : ∀ q, InjOn (fun v ↦ F (feature q, v)) (ball 0 r) ∧
      ∀ v ∈ ball (0 : D → EuclideanSpace ℝ (Fin 2)) r, ∀ w,
        ‖fiberDerivative F (feature q, v) w‖ ≤ C * ‖w‖ ∧
        ‖w‖ ≤ C * ‖fiberDerivative F (feature q, v) w‖) :
    (∀ q, InjOn (fun v ↦ tube (q, v)) (ball 0 r)) ∧
    ∃ e : ∀ q v, v ∈ ball (0 : D → EuclideanSpace ℝ (Fin 2)) r →
        (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] TangentSpace (sphereProductModel D) (tube (q, v)),
      (∀ q v (hv : v ∈ ball 0 r), (e q v hv).toContinuousLinearMap =
        mfderiv 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2)) (sphereProductModel D)
          (fun a ↦ tube (q, a)) v) ∧
      ∀ q v (hv : v ∈ ball 0 r) (w : D → EuclideanSpace ℝ (Fin 2)),
        ‖tangentSpaceCastModel (sphereProductModel D) (tube (q, v)) (e q v hv w)‖ ≤ C * ‖w‖ ∧
        ‖w‖ ≤ C * ‖tangentSpaceCastModel (sphereProductModel D) (tube (q, v)) (e q v hv w)‖ := by
  have hnorm (q : Q) (v w : D → EuclideanSpace ℝ (Fin 2)) :
      ‖fiberDerivative F (feature q, v) w‖ =
        ‖tangentSpaceCastModel (sphereProductModel D) (tube (q, v))
          (mfderiv 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2)) (sphereProductModel D)
            (fun a ↦ tube (q, a)) v w)‖ := by
    rw [roundProduct_fiberDerivative_eq F (feature q) _ v
      (hF.differentiable (by simp) _) ((hf q).mdifferentiableAt (by simp)) (he q)]
    exact norm_mvfderiv_sphereProductInclusion D _ _
  refine ⟨?_, ?_⟩
  · intro q v hv w hw h
    exact (hquant q).1 hv hw
      ((congrFun (he q) v).trans ((congrArg (sphereProductInclusion D) h).trans
        (congrFun (he q) w).symm))
  let L (q : Q) (v : D → EuclideanSpace ℝ (Fin 2)) :
      (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) :=
    (tangentSpaceCastModel (sphereProductModel D) (tube (q, v))).toContinuousLinearMap.comp
      (mfderiv 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2)) (sphereProductModel D) (fun a ↦ tube (q, a)) v)
  have hL (q : Q) (v : D → EuclideanSpace ℝ (Fin 2)) (hv : v ∈ ball 0 r) : Injective (L q v) := by
    apply (LinearMap.ker_eq_bot).1
    apply bot_unique
    intro w hw
    have hw' : L q v w = 0 := hw
    have h := ((hquant q).2 v hv w).2
    rw [hnorm] at h
    change ‖w‖ ≤ C * ‖L q v w‖ at h
    rw [hw', norm_zero, mul_zero] at h
    exact (Submodule.mem_bot ℝ).2 (norm_le_zero_iff.mp h)
  let e₀ (q : Q) (v : D → EuclideanSpace ℝ (Fin 2)) (hv : v ∈ ball 0 r) :
      (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (D → EuclideanSpace ℝ (Fin 2)) :=
    (LinearEquiv.ofBijective (L q v).toLinearMap
      ⟨hL q v hv, LinearMap.injective_iff_surjective.1 (hL q v hv)⟩).toContinuousLinearEquiv
  let e (q : Q) (v : D → EuclideanSpace ℝ (Fin 2)) (hv : v ∈ ball 0 r) :
      (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] TangentSpace (sphereProductModel D) (tube (q, v)) :=
    (e₀ q v hv).trans (tangentSpaceCastModel (sphereProductModel D) (tube (q, v))).symm
  have heD (q : Q) (v : D → EuclideanSpace ℝ (Fin 2)) (hv : v ∈ ball 0 r) :
      (e q v hv).toContinuousLinearMap =
        mfderiv 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2)) (sphereProductModel D)
          (fun a ↦ tube (q, a)) v := by
    ext w
    change (tangentSpaceCastModel (sphereProductModel D) (tube (q, v))).symm
      ((tangentSpaceCastModel (sphereProductModel D) (tube (q, v)))
        (mfderiv 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2)) (sphereProductModel D)
          (fun a ↦ tube (q, a)) v w)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  refine ⟨e, heD, fun q v hv w ↦ ?_⟩
  have h := (hquant q).2 v hv w
  rw [hnorm] at h
  have hh := DFunLike.congr_fun (heD q v hv) w
  change e q v hv w = mfderiv 𝓘(ℝ, D → EuclideanSpace ℝ (Fin 2)) (sphereProductModel D)
    (fun a ↦ tube (q, a)) v w at hh
  rw [hh]
  exact h

end JainFirst.Unconditional.StageGluing.Frames.Sections

end

/-! ## Uniform constants on the frame class -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Frames.Sections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- The value features and direction maps of the frame class. -/
def frameFeatureClass {E : Type} [Fintype E] (Λ : ℝ) :
    Set (RoundGraphSpatialFeature E ×
      ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))) :=
  (fun p : RoundGraphSpatialJetFeatures E ×
      ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ)) ↦ (p.1.1, p.2)) ''
    frameClass Λ

theorem isCompact_frameFeatureClass {E : Type} [Fintype E] (Λ : ℝ) :
    IsCompact (frameFeatureClass (E := E) Λ) := by
  have hc : Continuous (fun p : RoundGraphSpatialJetFeatures E ×
      ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ)) ↦ (p.1.1, p.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  exact (isCompact_frameClass Λ).image hc

/-- **Uniform constants.** One open neighbourhood `U` of the frame class, one fibre radius `r` and
one constant `C`, depending only on the graph, the axes and `Λ`: `U × ball 0 r` lies in the
parametric coefficient domain, and over the value features of the class the parametric ambient tube
is injective on `ball 0 r` with two-sided vertical derivative bounds `C`. -/
theorem exists_uniformFrameConstants {V E : Type} [Fintype E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) (Λ : ℝ) :
    ∃ r > (0 : ℝ), ∃ C > (0 : ℝ),
      ∃ U : Set (RoundGraphSpatialJetFeatures E ×
        ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))),
      IsOpen U ∧ frameClass Λ ⊆ U ∧
      U ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r ⊆ paramPrimary ⁻¹' paramDomain G φ a ∧
      ∀ f ∈ frameFeatureClass (E := E) Λ,
        InjOn (fun v : Dart E → EuclideanSpace ℝ (Fin 2) ↦ paramAmbient G φ a (f, v))
          (ball 0 r) ∧
        ∀ v ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r,
          ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
          ‖fiberDerivative (paramAmbient G φ a) (f, v) w‖ ≤ C * ‖w‖ ∧
          ‖w‖ ≤ C * ‖fiberDerivative (paramAmbient G φ a) (f, v) w‖ := by
  let O : Set ((RoundGraphSpatialJetFeatures E ×
      ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))) ×
        (Dart E → EuclideanSpace ℝ (Fin 2))) := paramPrimary ⁻¹' paramDomain G φ a
  have hO : IsOpen O :=
    (isOpen_paramDomain G φ a).preimage (contDiff_paramPrimary (E := E)).continuous
  have hK := isCompact_frameClass (E := E) Λ
  have hcenter : frameClass (E := E) Λ ×ˢ ({0} : Set (Dart E → EuclideanSpace ℝ (Fin 2))) ⊆ O := by
    rintro ⟨p, v⟩ ⟨hp, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    exact frameClass_center_mem G φ a hp
  obtain ⟨U, W, hU, hW, hKU, h0W, hprod⟩ :=
    generalized_tube_lemma hK isCompact_singleton hO hcenter
  obtain ⟨r₁, hr₁, hball⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds (h0W rfl))
  obtain ⟨r₂, hr₂, C, hC, hquant⟩ := exists_compact_fiberDerivative_radius (paramAmbient G φ a)
    (isCompact_frameFeatureClass (E := E) Λ) (contDiff_paramAmbient G φ a) (by
      rintro _ ⟨p, hp, rfl⟩
      exact paramFiberDerivative_zero_injective G φ a hp)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, C, hC, U, hU, hKU, ?_, ?_⟩
  · rintro ⟨p, x⟩ ⟨hp, hx⟩
    exact hprod ⟨hp, hball (ball_subset_ball (min_le_left _ _) hx)⟩
  · intro f hf
    obtain ⟨hinj, hnorm⟩ := hquant f hf
    exact ⟨hinj.mono (ball_subset_ball (min_le_right _ _)),
      fun v hv w ↦ hnorm v (ball_subset_ball (min_le_right _ _) hv) w⟩

section Core

variable {V E : Type} [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (a : Dart E → Vec3) {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened a))

/-- At every point of the plane, a true jet bounded by `Λ`, together with the direction map of the
core, lies in the frame class (the closed strip is not needed here). -/
theorem jetAt_mem_frameClass {Λ : ℝ} {z : ℝ × ℝ}
    (hΛ : ‖mixedStageCompatibleCoreSpatialJetAt G a u T z‖ ≤ Λ) :
    (mixedStageCompatibleCoreSpatialJetAt G a u T z, coreDirection G a u) ∈ frameClass Λ := by
  refine ⟨hΛ, fun d ↦ ?_, fun d ↦ ?_, fun w d ↦ ?_⟩
  · exact unitSphere_dotProduct_self
      ((u.straightened a) (stripParameter z.1, chordParameter z.2) d)
  · exact (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1
      ((T.coords d).orthogonal (stripParameter z.1, chordParameter z.2))).1
  · exact ⟨coreDirection_norm G a u w d,
      coreDirection_orthogonal G a u T (stripParameter z.1, chordParameter z.2) w d⟩

/-- The value features at a point of the plane are those of its clamp into the closed strip. -/
theorem featureMap_clamp (z : ℝ × ℝ) :
    mixedStageCompatibleCoreSpatialFeatureMap G a u T (z.1, (chordParameter z.2 : ℝ)) =
      mixedStageCompatibleCoreSpatialFeatureMap G a u T z := by
  simp only [mixedStageCompatibleCoreSpatialFeatureMap, projIcc_val]

theorem clamp_mem_closedStrip (z : ℝ × ℝ) :
    (z.1, (chordParameter z.2 : ℝ)) ∈ Floer.closedStrip :=
  (chordParameter z.2).property

/-- Under a jet bound on the closed strip, the value features at every point of the plane, with
the direction map of the core, lie in the value features of the frame class. -/
theorem featureMap_mem_frameFeatureClass {Λ : ℝ}
    (hΛ : ∀ z ∈ Floer.closedStrip, ‖mixedStageCompatibleCoreSpatialJetAt G a u T z‖ ≤ Λ)
    (z : ℝ × ℝ) :
    (mixedStageCompatibleCoreSpatialFeatureMap G a u T z, coreDirection G a u) ∈
      frameFeatureClass (E := E) Λ := by
  refine ⟨(mixedStageCompatibleCoreSpatialJetAt G a u T (z.1, (chordParameter z.2 : ℝ)),
      coreDirection G a u),
    jetAt_mem_frameClass G a u T (hΛ _ (clamp_mem_closedStrip z)), ?_⟩
  change (mixedStageCompatibleCoreSpatialFeatureMap G a u T (z.1, (chordParameter z.2 : ℝ)),
    coreDirection G a u) = _
  rw [featureMap_clamp]

/-- **The actual compact tube of every jet-bounded core has the uniform radius.** Injectivity on
`ball 0 r` and the inverse fibre frame with constant `C`, at every point of the plane, from the
uniform constants of the frame class. -/
theorem coreCompactTube_fiberChart {Λ r C : ℝ}
    (hquant : ∀ f ∈ frameFeatureClass (E := E) Λ,
      InjOn (fun v : Dart E → EuclideanSpace ℝ (Fin 2) ↦ paramAmbient G φ a (f, v)) (ball 0 r) ∧
      ∀ v ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r,
        ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
        ‖fiberDerivative (paramAmbient G φ a) (f, v) w‖ ≤ C * ‖w‖ ∧
        ‖w‖ ≤ C * ‖fiberDerivative (paramAmbient G φ a) (f, v) w‖)
    (hΛ : ∀ z ∈ Floer.closedStrip, ‖mixedStageCompatibleCoreSpatialJetAt G a u T z‖ ≤ Λ) :
    (∀ z : ℝ × ℝ, InjOn (fun v : Dart E → EuclideanSpace ℝ (Fin 2) ↦
        mixedStageCompatibleCoreSpatialCompactTube G φ a u T
          ((stripParameter z.1, chordParameter z.2), v)) (ball 0 r)) ∧
    ∃ e : ∀ (z : ℝ × ℝ) (v : Dart E → EuclideanSpace ℝ (Fin 2)),
        v ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r →
        (Dart E → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] TangentSpace (sphereProductModel (Dart E))
          (mixedStageCompatibleCoreSpatialCompactTube G φ a u T
            ((stripParameter z.1, chordParameter z.2), v)),
      (∀ z v (hv : v ∈ ball 0 r), (e z v hv).toContinuousLinearMap =
        mfderiv 𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (sphereProductModel (Dart E))
          (fun y ↦ mixedStageCompatibleCoreSpatialCompactTube G φ a u T
            ((stripParameter z.1, chordParameter z.2), y)) v) ∧
      ∀ z v (hv : v ∈ ball 0 r) (w : Dart E → EuclideanSpace ℝ (Fin 2)),
        ‖tangentSpaceCastModel (sphereProductModel (Dart E))
            (mixedStageCompatibleCoreSpatialCompactTube G φ a u T
              ((stripParameter z.1, chordParameter z.2), v)) (e z v hv w)‖ ≤ C * ‖w‖ ∧
        ‖w‖ ≤ C * ‖tangentSpaceCastModel (sphereProductModel (Dart E))
            (mixedStageCompatibleCoreSpatialCompactTube G φ a u T
              ((stripParameter z.1, chordParameter z.2), v)) (e z v hv w)‖ := by
  refine roundProduct_fiberChart_of_bounds
    (fun z : ℝ × ℝ ↦ mixedStageCompatibleCoreSpatialFeatureMap G a u T z)
    (mixedStageCompatibleCoreSpatialAmbient G φ a u)
    (contDiff_mixedStageCompatibleCoreSpatialAmbient G φ a u)
    (fun b : (ℝ × ℝ) × (Dart E → EuclideanSpace ℝ (Fin 2)) ↦
      mixedStageCompatibleCoreSpatialCompactTube G φ a u T
        ((stripParameter b.1.1, chordParameter b.1.2), b.2))
    (fun z ↦ contMDiff_mixedStageCompatibleCoreSpatialCompactTube_fiber G φ a u T
      (stripParameter z.1, chordParameter z.2))
    (fun z ↦ mixedStageCompatibleCoreSpatialAmbient_eq_compactTube G φ a u T
      (stripParameter z.1, chordParameter z.2)) (fun z ↦ ?_)
  obtain ⟨hinj, hnorm⟩ := hquant _ (featureMap_mem_frameFeatureClass G a u T hΛ z)
  refine ⟨fun v hv w hw h ↦ ?_, fun v hv w ↦ ?_⟩
  · apply hinj hv hw
    dsimp only at h ⊢
    rw [paramAmbient_core, paramAmbient_core]
    exact h
  · rw [← fiberDerivative_paramAmbient_core G φ a u]
    exact hnorm v hv w

end Core

end JainFirst.Unconditional.StageGluing.Frames.Sections
