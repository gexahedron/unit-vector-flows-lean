module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceCompactQuadratic
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficientDomain
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialTube
import all JainFirst.Floer.V4.PairExistence.GraphVertexRotationLift

/-!
# Parametric coefficient maps of the mixed-stage spatial tube (package N1a)

The actual coefficient maps `mixedStageCompatibleCoreSpatialPrincipal` and
`mixedStageCompatibleCoreSpatialZerothResidual` of a compatible core `u` read the core only
through the fixed tangent direction map `Pairwise.fixedRawDirection G a u` (the differential of the
sphere inclusion at the straightened midpoint of the core). Here that direction map becomes a
free parameter `L : Fibre →L[ℝ] Raw`, giving one family of smooth maps on
`(Jets × (Fibre →L[ℝ] Raw)) × Fibre`, smooth on one open domain, and the actual maps of every
core are the specialisations `L = fixedRawDirection G a u` (identities proved below, for every
jet and every displacement).
-/

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator


@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (a : Dart E → Vec3)

local notation "D" => Dart E
local notation "Raw" => (Dart E → Fin 3 → ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dart E → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Dir" => ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))

/-- Physical direction coordinates: frame matrices applied to a parametric tangent direction. -/
def paramDirection (M : Dart E → Matrix (Fin 3) (Fin 3) ℝ) (L : Dir) (w : Fibre) : Raw :=
  fun d ↦ M d *ᵥ L w d

/-- The ambient tube with the direction map as a parameter. -/
def paramAmbient (b : (Features × Dir) × Fibre) : Ambient :=
  mixedStageAmbientTube G φ a b.1.1.1 b.1.1.2.1 (paramDirection b.1.1.2.2 b.1.2 b.2)

theorem contDiff_paramDirection :
    ContDiff ℝ ∞ (fun b : (Features × Dir) × Fibre ↦ paramDirection b.1.1.2.2 b.1.2 b.2) := by
  have hL : ContDiff ℝ ∞ (fun b : (Features × Dir) × Fibre ↦ b.1.2 b.2) :=
    (contDiff_snd.comp contDiff_fst).clm_apply contDiff_snd
  apply contDiff_pi.2
  intro d
  have hM : ContDiff ℝ ∞ (fun b : (Features × Dir) × Fibre ↦ b.1.1.2.2 d) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dart E ↦ Matrix (Fin 3) (Fin 3) ℝ) d).contDiff.comp
      (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst)))
  have hLd : ContDiff ℝ ∞ (fun b : (Features × Dir) × Fibre ↦ b.1.2 b.2 d) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Dart E ↦ Fin 3 → ℝ) d).contDiff.comp hL
  exact contDiff_mulVec_three.comp (hM.prodMk hLd)

theorem contDiff_paramAmbient : ContDiff ℝ ∞ (paramAmbient G φ a) := by
  have ht : ContDiff ℝ ∞ (fun b : (Features × Dir) × Fibre ↦ b.1.1.1) :=
    contDiff_fst.comp (contDiff_fst.comp contDiff_fst)
  have hx : ContDiff ℝ ∞ (fun b : (Features × Dir) × Fibre ↦ b.1.1.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))
  exact (contDiff_mixedStageAmbientTube G φ a).comp
    (ht.prodMk (hx.prodMk (contDiff_paramDirection (E := E))))

/-- The value features and the direction parameter of a jet point. -/
def paramPrimary (p : (Jets × Dir) × Fibre) : (Features × Dir) × Fibre :=
  ((p.1.1.1, p.1.2), p.2)

theorem contDiff_paramPrimary : ContDiff ℝ ∞ (paramPrimary (E := E)) :=
  ((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
    (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd

/-- The open domain of the parametric Gram inverse and ambient structure. -/
def paramDomain : Set ((Features × Dir) × Fibre) :=
  {b | Injective (fiberDerivative (paramAmbient G φ a) b) ∧
    paramAmbient G φ a b ∈ sphereProductAmbientOpen (Dart E)}

theorem contDiff_paramVertical : ContDiff ℝ ∞ (fiberDerivative (paramAmbient G φ a)) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_paramAmbient G φ a)).2.clm_comp contDiff_const

theorem isOpen_paramDomain : IsOpen (paramDomain G φ a) :=
  ((isOpen_spatialGramDomain (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E))).preimage
      (contDiff_paramVertical G φ a).continuous).inter
    ((sphereProductAmbientOpen (Dart E)).isOpen.preimage (contDiff_paramAmbient G φ a).continuous)

/-- The parametric Gram inverse of the vertical derivative. -/
def paramRead (b : (Features × Dir) × Fibre) : Ambient →L[ℝ] Fibre :=
  spatialGramLeftInverse (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E)) (fiberDerivative (paramAmbient G φ a) b)

theorem contDiffOn_paramRead : ContDiffOn ℝ ∞ (paramRead G φ a) (paramDomain G φ a) :=
  (contDiffOn_spatialGramLeftInverse (n := ⊤) (roundGraphSpatialFibreHilbert (E := E))
    (roundGraphSpatialAmbientHilbert (E := E))).comp
      (contDiff_paramVertical G φ a).contDiffOn (fun _ h ↦ h.1)

/-- The parametric ambient complex structure. -/
def paramComplex
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (b : (Features × Dir) × Fibre) : Ambient →L[ℝ] Ambient :=
  roundSpatialAmbientStructure (Dart E) J (b.1.1.1, paramAmbient G φ a b)

theorem contDiffOn_paramComplex
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) :
    ContDiffOn ℝ ∞ (paramComplex G φ a J) (paramDomain G φ a) := by
  apply (contDiffOn_roundSpatialAmbientStructure (Dart E) J).comp
    (((contDiff_fst.comp (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_paramAmbient G φ a)).contDiffOn)
  exact fun _ h ↦ ⟨mem_univ _, h.2⟩

/-- The parametric horizontal derivative along the value features. -/
def paramHorizontal (b : (Features × Dir) × Fibre) : Features →L[ℝ] Ambient :=
  (fderiv ℝ (paramAmbient G φ a) b).comp
    ((ContinuousLinearMap.inl ℝ (Features × Dir) Fibre).comp (ContinuousLinearMap.inl ℝ Features Dir))

theorem contDiff_paramHorizontal : ContDiff ℝ ∞ (paramHorizontal G φ a) :=
  (contDiff_infty_iff_fderiv.1 (contDiff_paramAmbient G φ a)).2.clm_comp contDiff_const

/-- The parametric principal coefficient. -/
def paramPrincipal
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (p : (Jets × Dir) × Fibre) : Fibre →L[ℝ] Fibre :=
  (paramRead G φ a (paramPrimary p)).comp
    ((paramComplex G φ a J (paramPrimary p)).comp
      (fiberDerivative (paramAmbient G φ a) (paramPrimary p)))

/-- The parametric zeroth residual. -/
def paramZerothResidual
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (p : (Jets × Dir) × Fibre) : Fibre :=
  paramRead G φ a (paramPrimary p)
    (paramHorizontal G φ a (paramPrimary p) p.1.1.2.1 +
      paramComplex G φ a J (paramPrimary p)
        (paramHorizontal G φ a (paramPrimary p) p.1.1.2.2 -
          spatialAmbientHeightField (Dart E) a (paramAmbient G φ a (paramPrimary p))))

theorem contDiffOn_paramPrincipal
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) :
    ContDiffOn ℝ ∞ (paramPrincipal G φ a J) (paramPrimary ⁻¹' paramDomain G φ a) := by
  let U : Set ((Jets × Dir) × Fibre) := paramPrimary ⁻¹' paramDomain G φ a
  have hP : ContDiffOn ℝ ∞ (paramPrimary (E := E)) U := (contDiff_paramPrimary (E := E)).contDiffOn
  have hM : MapsTo (paramPrimary (E := E)) U (paramDomain G φ a) := fun _ h ↦ h
  have hread := (contDiffOn_paramRead G φ a).comp hP hM
  have hj := (contDiffOn_paramComplex G φ a J).comp hP hM
  have hv := (contDiff_paramVertical G φ a).comp_contDiffOn hP
  exact hread.clm_comp (hj.clm_comp hv)

theorem contDiffOn_paramZerothResidual
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) :
    ContDiffOn ℝ ∞ (paramZerothResidual G φ a J) (paramPrimary ⁻¹' paramDomain G φ a) := by
  let U : Set ((Jets × Dir) × Fibre) := paramPrimary ⁻¹' paramDomain G φ a
  have hP : ContDiffOn ℝ ∞ (paramPrimary (E := E)) U := (contDiff_paramPrimary (E := E)).contDiffOn
  have hM : MapsTo (paramPrimary (E := E)) U (paramDomain G φ a) := fun _ h ↦ h
  have hread := (contDiffOn_paramRead G φ a).comp hP hM
  have hj := (contDiffOn_paramComplex G φ a J).comp hP hM
  have hd := (contDiff_paramHorizontal G φ a).comp_contDiffOn hP
  have hs : ContDiffOn ℝ ∞ (fun p : (Jets × Dir) × Fibre ↦ p.1.1.2.1) U :=
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).contDiffOn
  have ht : ContDiffOn ℝ ∞ (fun p : (Jets × Dir) × Fibre ↦ p.1.1.2.2) U :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).contDiffOn
  have hv := ((spatialAmbientHeightField (Dart E) a).contDiff.comp
    ((contDiff_paramAmbient G φ a).comp (contDiff_paramPrimary (E := E)))).contDiffOn (s := U)
  exact hread.clm_apply ((hd.clm_apply hs).add (hj.clm_apply ((hd.clm_apply ht).sub hv)))

end JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

end

/-! ## The actual coefficient maps of a core are specialisations

This part is not exposed: it unfolds the private direction map `fixedRawDirection`. -/

public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  (a : Dart E → Vec3)

local notation "D" => Dart E
local notation "Raw" => (Dart E → Fin 3 → ℝ)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (Dart E → Vec3)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Dir" => ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))


section Core

variable {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)

/-- The tangent direction map of a compatible core (the differential of the sphere inclusion at
the straightened midpoint of the core, read in raw coordinates). -/
def coreDirection : Dir := fixedRawDirection G a u

theorem paramAmbient_core (f : Features) (w : Fibre) :
    paramAmbient G φ a ((f, coreDirection G a u), w) =
      mixedStageCompatibleCoreSpatialAmbient G φ a u (f, w) := by rfl

theorem fiberDerivative_paramAmbient_core (f : Features) (w : Fibre) :
    fiberDerivative (paramAmbient G φ a) ((f, coreDirection G a u), w) =
      fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ a u) (f, w) := by
  have h₁ := hasFDerivAt_fiberDerivative (paramAmbient G φ a) (p := ((f, coreDirection G a u), w))
    ((contDiff_paramAmbient G φ a).differentiable (by simp) _)
  have h₂ := hasFDerivAt_fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ a u)
    (p := (f, w)) ((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ a u).differentiable (by simp) _)
  exact h₁.unique h₂

theorem paramHorizontal_core (f : Features) (w : Fibre) :
    paramHorizontal G φ a ((f, coreDirection G a u), w) =
      mixedStageCompatibleCoreSpatialHorizontal G φ a u (f, w) := by
  let ι₁ : Features → (Features × Dir) × Fibre := fun g ↦ ((g, coreDirection G a u), w)
  let ι₂ : Features → Features × Fibre := fun g ↦ (g, w)
  have hι₁ : HasFDerivAt ι₁
      ((ContinuousLinearMap.inl ℝ (Features × Dir) Fibre).comp (ContinuousLinearMap.inl ℝ Features Dir)) f := by
    have h := ((ContinuousLinearMap.inl ℝ (Features × Dir) Fibre).comp
      (ContinuousLinearMap.inl ℝ Features Dir)).hasFDerivAt (x := f) |>.add_const
        (((0 : Features), coreDirection G a u), w)
    convert h using 1
    funext g
    simp [ι₁]
  have hι₂ : HasFDerivAt ι₂ (ContinuousLinearMap.inl ℝ Features Fibre) f := by
    have h := (ContinuousLinearMap.inl ℝ Features Fibre).hasFDerivAt (x := f) |>.add_const
      ((0 : Features), w)
    convert h using 1
    funext g
    simp [ι₂]
  have h₁ := (((contDiff_paramAmbient G φ a).differentiable (by simp) (ι₁ f)).hasFDerivAt).comp f hι₁
  have h₂ := (((contDiff_mixedStageCompatibleCoreSpatialAmbient G φ a u).differentiable (by simp)
    (ι₂ f)).hasFDerivAt).comp f hι₂
  exact h₁.unique h₂

theorem paramRead_core (f : Features) (w : Fibre) :
    paramRead G φ a ((f, coreDirection G a u), w) =
      mixedStageCompatibleCoreSpatialRead G φ a u (f, w) := by
  change spatialGramLeftInverse (roundGraphSpatialFibreHilbert (E := E))
      (roundGraphSpatialAmbientHilbert (E := E))
      (fiberDerivative (paramAmbient G φ a) ((f, coreDirection G a u), w)) =
    spatialGramLeftInverse (roundGraphSpatialFibreHilbert (E := E))
      (roundGraphSpatialAmbientHilbert (E := E))
      (fiberDerivative (mixedStageCompatibleCoreSpatialAmbient G φ a u) (f, w))
  rw [fiberDerivative_paramAmbient_core]

theorem paramComplex_core
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (f : Features) (w : Fibre) :
    paramComplex G φ a J ((f, coreDirection G a u), w) =
      mixedStageCompatibleCoreSpatialComplex G φ a u J (f, w) := by
  rfl

theorem principal_eq_param
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (q : Jets) (w : Fibre) :
    mixedStageCompatibleCoreSpatialPrincipal G φ a u J (q, w) =
      paramPrincipal G φ a J ((q, coreDirection G a u), w) := by
  change _ = (paramRead G φ a ((q.1, coreDirection G a u), w)).comp
      ((paramComplex G φ a J ((q.1, coreDirection G a u), w)).comp
        (fiberDerivative (paramAmbient G φ a) ((q.1, coreDirection G a u), w)))
  rw [paramRead_core, paramComplex_core, fiberDerivative_paramAmbient_core]
  rfl

theorem zerothResidual_eq_param
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (q : Jets) (w : Fibre) :
    mixedStageCompatibleCoreSpatialZerothResidual G φ a u J (q, w) =
      paramZerothResidual G φ a J ((q, coreDirection G a u), w) := by
  change _ = paramRead G φ a ((q.1, coreDirection G a u), w)
      (paramHorizontal G φ a ((q.1, coreDirection G a u), w) q.2.1 +
        paramComplex G φ a J ((q.1, coreDirection G a u), w)
          (paramHorizontal G φ a ((q.1, coreDirection G a u), w) q.2.2 -
            spatialAmbientHeightField (Dart E) a
              (paramAmbient G φ a ((q.1, coreDirection G a u), w))))
  rw [paramRead_core, paramComplex_core, paramHorizontal_core, paramAmbient_core]
  rfl

/-- The Hadamard factors of the zeroth residuals agree as well (same function of the
displacement). -/
theorem fiberHadamardFactor_zerothResidual_eq_param
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
      (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤) (q : Jets) (w : Fibre) :
    JainFirst.Analysis.fiberHadamardFactor (mixedStageCompatibleCoreSpatialZerothResidual G φ a u J)
        (q, w) =
      JainFirst.Analysis.fiberHadamardFactor (paramZerothResidual G φ a J)
        ((q, coreDirection G a u), w) := by
  have h : (fun v : Fibre ↦ mixedStageCompatibleCoreSpatialZerothResidual G φ a u J (q, v)) =
      fun v ↦ paramZerothResidual G φ a J ((q, coreDirection G a u), v) :=
    funext fun v ↦ zerothResidual_eq_param G φ a u J q v
  simp only [JainFirst.Analysis.fiberHadamardFactor]
  rw [h]

/-- Each dart component of the core direction map is an isometric embedding of the model fibre
(Euclidean norms). -/
theorem coreDirection_norm (w : Fibre) (d : Dart E) :
    ‖(toLp 2 (coreDirection G a u w d) : EuclideanSpace ℝ (Fin 3))‖ = ‖w d‖ :=
  norm_mvfderiv_unitSphere_coe
    ((u.straightened a) (stripTransportMidpoint, stripTransportMidpoint) d) (w d)

/-- Transported by the actual frame matrices, the core direction is tangent to the actual
straightened point. -/
theorem coreDirection_orthogonal (T : StripProductTransport (u.straightened a))
    (q : ChordInterval × ChordInterval) (w : Fibre) (d : Dart E) :
    (T.matrixMap q d *ᵥ coreDirection G a u w d) ⬝ᵥ ofLp ((u.straightened a) q d : Vec3) = 0 := by
  have h := congrFun (mixedStageCompatibleCoreSpatialDirection_eq_native G a u T q w) d
  change T.matrixMap q d *ᵥ coreDirection G a u w d =
    dartRawTangent ((u.straightened a) q) (T.tangentFromModel q w) d at h
  rw [h]
  exact sphereRawTangent_dotProduct ((u.straightened a) q d) ((T.tangentFromModel q w) d)

end Core

end JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

end
