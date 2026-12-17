module

public import JainFirst.Unconditional.StageGluing.Frames.Sections.Radius
public import JainFirst.Unconditional.StageGluing.Frames.Sections.Tube
public import JainFirst.Pairwise.OrdinaryStagePreglueSection
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain

/-!
# The bounded jet background and the coefficient section on the uniform domain (package N0c, part 3)

* Background. The true jet `mixedStageCompatibleCoreSpatialJetAt` of a core and a rotation transport
  is continuous on the closed strip (the feature map is smooth there). Composed with the clamp
  `(s, t) ↦ (s, chordParameter t)` it is a continuous function on the plane, bounded by `Λ` as soon
  as the jet is bounded by `Λ` on the closed strip, and equal to the true jet on the closed strip.
  No estimate at the compactified tails is needed: the jet bound is the boundedness, and the closure
  of the range lies in the (closed) frame-class slice of the core direction.
* Coefficient section. Copy of `exists_coefficientSection_of_jetBackground` with the per-core
  coefficient domain and radius replaced by the uniform ones of `exists_uniformFrameConstants`: the
  domain is the slice `{q | (q, coreDirection) ∈ U}` of one fixed open neighbourhood `U` of the frame
  class (this replaces the hypothesis `hCompact` of the template), and the tube is the tube of radius
  exactly `r` of `exists_spatialStripTube_of_radius`.
-/

open Function Manifold Matrix Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Frames.Sections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- **The clamped true jet.** Under a jet bound `Λ` on the closed strip, the true jet composed with
the clamp into the closed strip is a bounded continuous background on the plane; it equals the true
jet on the closed strip. -/
theorem exists_framedBackground {V E : Type} [Fintype E] (G : Graph V E) (a : Dart E → Vec3)
    {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
    (T : StripProductTransport (u.straightened a)) {Λ : ℝ}
    (hΛ : ∀ z ∈ Floer.closedStrip, ‖mixedStageCompatibleCoreSpatialJetAt G a u T z‖ ≤ Λ) :
    ∃ b : (ℝ × ℝ) →ᵇ RoundGraphSpatialJetFeatures E,
      (∀ z, b z = mixedStageCompatibleCoreSpatialJetAt G a u T (z.1, (chordParameter z.2 : ℝ))) ∧
      ∀ z ∈ Floer.closedStrip, b z = mixedStageCompatibleCoreSpatialJetAt G a u T z := by
  let clamp (z : ℝ × ℝ) : ℝ × ℝ := (z.1, (chordParameter z.2 : ℝ))
  have hClamp : Continuous clamp :=
    continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hmem (z : ℝ × ℝ) : clamp z ∈ Floer.closedStrip := clamp_mem_closedStrip z
  let f := mixedStageCompatibleCoreSpatialFeatureMap G a u T
  have hf : ContDiffOn ℝ ∞ f Floer.closedStrip :=
    contDiffOn_mixedStageCompatibleCoreSpatialFeatureMap G a u T
  have hU : UniqueDiffOn ℝ Floer.closedStrip := by
    have heq : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
      ext z
      simp only [Floer.closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
    rw [heq]
    exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
  have hQ : ContinuousOn (fderivWithin ℝ f Floer.closedStrip) Floer.closedStrip :=
    hf.continuousOn_fderivWithin hU (by simp)
  have hjet : ContinuousOn (mixedStageCompatibleCoreSpatialJetAt G a u T) Floer.closedStrip :=
    (hf.continuousOn.prodMk ((hQ.clm_apply continuousOn_const).prodMk
      (hQ.clm_apply continuousOn_const))).congr fun _ _ ↦ rfl
  have hc : Continuous (fun z ↦ mixedStageCompatibleCoreSpatialJetAt G a u T (clamp z)) :=
    hjet.comp_continuous hClamp hmem
  let b := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z ↦ mixedStageCompatibleCoreSpatialJetAt G a u T (clamp z)) hc Λ (fun z ↦ hΛ _ (hmem z))
  refine ⟨b, fun z ↦ rfl, fun z hz ↦ ?_⟩
  change mixedStageCompatibleCoreSpatialJetAt G a u T (clamp z) = _
  have hcz : clamp z = z := Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
  rw [hcz]

/-- **Coefficient section on the uniform domain, with tube radius exactly `r`.** For the uniform
constants `(r, C, U)` of the frame class of bound `Λ`, every core with a rotation transport whose
true jet is bounded by `Λ` on the closed strip carries a coefficient section (for any strip datum
`A` with the round Hamiltonian of the axes and any weight `δ ≥ 0`) whose tube has radius `r`. Its
background is the true jet on the closed strip (field `background_eq`). -/
theorem exists_framedCoefficientSection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {stage : Finset E}
    (u : MixedStageCompatibleCoreMap G stage) (T : StripProductTransport (u.straightened a))
    (A : StripData (sphereProductForm (Dart E))) (δ : ℝ)
    (hH : A.hamiltonian = (mixedStageRoundData a).hamiltonian) (hδ : 0 ≤ δ)
    {Λ r C : ℝ} (hr : 0 < r) (hC : 0 < C)
    {U : Set (RoundGraphSpatialJetFeatures E ×
      ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ)))}
    (hU : IsOpen U) (hKU : frameClass Λ ⊆ U)
    (hUr : U ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r ⊆
      paramPrimary ⁻¹' paramDomain G φ a)
    (hquant : ∀ f ∈ frameFeatureClass (E := E) Λ,
      InjOn (fun v : Dart E → EuclideanSpace ℝ (Fin 2) ↦ paramAmbient G φ a (f, v)) (ball 0 r) ∧
      ∀ v ∈ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r,
        ∀ w : Dart E → EuclideanSpace ℝ (Fin 2),
        ‖fiberDerivative (paramAmbient G φ a) (f, v) w‖ ≤ C * ‖w‖ ∧
        ‖w‖ ≤ C * ‖fiberDerivative (paramAmbient G φ a) (f, v) w‖)
    (hΛ : ∀ z ∈ Floer.closedStrip, ‖mixedStageCompatibleCoreSpatialJetAt G a u T z‖ ≤ Λ) :
    ∃ Cs : CoefficientSection G φ a u T A δ, Cs.tube.radius = r := by
  obtain ⟨hInj, e, heD, hNorm⟩ := coreCompactTube_fiberChart G φ a u T hquant hΛ
  obtain ⟨S, hRad, hTube, hMap, hEnd, hPlanes, hFrameNorm⟩ :=
    exists_spatialStripTube_of_radius G φ a u T δ hδ hr hC hInj e heD hNorm
  obtain ⟨b, hbClamp, hbJet⟩ := exists_framedBackground G a u T hΛ
  have hHeight := mixedStageCompatibleCore_chordVectorField a hH
  let L := coreDirection G a u
  let ι : RoundGraphSpatialJetFeatures E → RoundGraphSpatialJetFeatures E ×
      ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ)) := fun q ↦ (q, L)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  let Uc : Set (RoundGraphSpatialJetFeatures E) := ι ⁻¹' U
  have hUc : IsOpen Uc := hU.preimage hι
  have hSlice : IsClosed (ι ⁻¹' frameClass Λ) := (isClosed_frameClass Λ).preimage hι
  have hB : b ∈ boundedCompositionDomain Uc := by
    have hrange : range b ⊆ ι ⁻¹' frameClass Λ := by
      rintro _ ⟨z, rfl⟩
      change (b z, L) ∈ frameClass Λ
      rw [hbClamp z]
      exact jetAt_mem_frameClass G a u T (hΛ _ (clamp_mem_closedStrip z))
    exact fun x hx ↦ hKU (closure_minimal hrange hSlice hx)
  have hDomain : Uc ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S.radius ⊆
      roundGraphSpatialPrimary ⁻¹' mixedStageCompatibleCoreSpatialCoefficientDomain G φ a u := by
    rintro ⟨q, x⟩ ⟨hq, hx⟩
    rw [hRad] at hx
    have hmem : ((q, L), x) ∈ U ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) r := ⟨hq, hx⟩
    have hP : paramPrimary ((q, L), x) ∈ paramDomain G φ a := hUr hmem
    have hinj : Injective (fiberDerivative (paramAmbient G φ a) ((q.1, L), x)) := hP.1
    have hamb : paramAmbient G φ a ((q.1, L), x) ∈ sphereProductAmbientOpen (Dart E) := hP.2
    show Injective (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ a u) (q.1, x)) ∧
      mixedStageCompatibleCoreSpatialAmbient G φ a u (q.1, x) ∈ sphereProductAmbientOpen (Dart E)
    refine ⟨?_, ?_⟩
    · rw [← fiberDerivative_paramAmbient_core G φ a u]
      exact hinj
    · rw [← paramAmbient_core G φ a u]
      exact hamb
  have hG := (contDiffOn_mixedStageCompatibleCoreSpatialPrincipal G φ a u A.complexStructure).mono
    hDomain
  have hF := (contDiffOn_mixedStageCompatibleCoreSpatialZerothResidual G φ a u
    A.complexStructure).mono hDomain
  have hCdom (z : ℝ × ℝ) (hz : z ∈ Floer.closedStrip) (x : Dart E → EuclideanSpace ℝ (Fin 2))
      (hx : x ∈ ball 0 S.radius) :
      (mixedStageCompatibleCoreSpatialFeatureMap G a u T z, x) ∈
        mixedStageCompatibleCoreSpatialCoefficientDomain G φ a u := by
    have hmem : (mixedStageCompatibleCoreSpatialJetAt G a u T z, x) ∈
        Uc ×ˢ ball (0 : Dart E → EuclideanSpace ℝ (Fin 2)) S.radius :=
      ⟨hKU (jetAt_mem_frameClass G a u T (hΛ z hz)), hx⟩
    have h := hDomain hmem
    have he : roundGraphSpatialPrimary (mixedStageCompatibleCoreSpatialJetAt G a u T z, x) =
        (mixedStageCompatibleCoreSpatialFeatureMap G a u T z, x) := rfl
    rw [mem_preimage, he] at h
    exact h
  refine ⟨⟨S, b, Uc, hUc, hG, hF, hB, hbJet, hTube, hMap, hEnd, ?_, hPlanes, hFrameNorm⟩, hRad⟩
  intro z hz x hx
  rw [hbJet z (Ioo_subset_Icc_self hz)]
  exact ⟨mixedStageCompatibleCoreSpatialPrincipal_eq_pair G φ a u T S hTube A
      z (Ioo_subset_Icc_self hz) x hx (hCdom z (Ioo_subset_Icc_self hz) x hx),
    mixedStageCompatibleCoreSpatialZerothResidual_eq_pair G φ a u T S hTube A hHeight
      z hz x hx (hCdom z (Ioo_subset_Icc_self hz) x hx)⟩

end JainFirst.Unconditional.StageGluing.Frames.Sections
