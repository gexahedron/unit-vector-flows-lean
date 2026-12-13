module

public import JainFirst.Unconditional.MovingEndCoverage.Tail
public import JainFirst.Native.StripSpatialSection
public import JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.NativeInterface.V2.StripSpaces
import all JainFirst.Native.BlockF2TraceBound

/-! The original late Q correction solves the complete framed weak equation.
The fixed true neck uses only a fibre Hadamard factor, based at its actual
displaced zero state; its generally nonzero offset is added back exactly. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationData
  Unconditional.ContinuationEndJets NativeSelectedContinuationSection
  NativeCylindricalSelectedComparison NativeRelativeContinuationSection
  NativeRelativeContinuationMoving.Readout
open JainFirst.Unconditional.ContinuationBreakingFrames JainFirst.Unconditional.MovingEndCoverage
open JainFirst.Native.StripAnalysis JainFirst.StripGluing.Sobolev

set_option autoImplicit false
set_option synthInstance.maxSize 1200
set_option maxRecDepth 4096
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 64000

local instance actualWeakLp : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => ReferenceFeature D
local notation "Jet" => ReferenceJet D
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
local notation "Base" => (CobordismFixedBoundaryFeatures Fibre Ambient)
local notation "S₀" => Floer.closedStrip
local notation "Λ" => HilbertParameters
local notation "Y" => StripLp (E := Fibre) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance actualWeakFinite : FiniteDimensional ℝ Base := by
  unfold CobordismFixedBoundaryFeatures
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Ambient) := ContinuousLinearMap.finiteDimensional
  infer_instance
local instance actualWeakProper : ProperSpace (Point →L[ℝ] Feature) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₀ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (j₁ : SmoothEmbedding I₁
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D)) ∞ N₁ (CobordismFixedBoundaryAmbient (D → UnitSphere)))
  (K₀ : Set ((UnitSphere × UnitSphere) × (D → UnitSphere))) (T₀ δ : ℝ)
variable {form : SmoothTwoForm
    (ModelWithCorners.prod
      (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
      (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    {A : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (Kplus Kminus : AdmissibleContinuationFamily (ContinuationData.ofStripData A) A A O K)
    (bplus bminus : HilbertParameters) (c : HilbertParameters × HilbertParameters)
local notation "Datum" T:max => translatedData Kplus Kminus bplus bminus T c


open NativeRelativeContinuationMoving
local notation "Param" => ℝ × (Λ × Λ)
local notation "familyD" => (fun p : Param ↦ translatedData Kplus Kminus bplus bminus (Prod.fst p) (Prod.snd p))
local notation "Read" B:max => endReadout W forward T₀ (EndBounds.readout B)
local notation "Pjet" => (Coefficients.parameterAmbientStructure incl fullAmbientNormalize familyD)
local notation "Fjet" => (Coefficients.parameterAmbientHamiltonian incl fullAmbientNormalize familyD)
local notation "Equation" B:max y:max => EndEquation W forward j₀ j₁ K₀ T₀ δ
  Kplus Kminus bplus bminus c B y

local instance actualWeakJet : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

set_option quotPrecheck false
local notation "readParam" B:max => (fun p : Param × (Feature × Fibre) ↦
  endPhysical W forward T₀ B (p.1.1,p.2))
local notation "pt" x:max => (((T₀+(x).2.2,c),(x).1,(x).2.1) : Param × (Jet × Fibre))
local notation "GP" B:max => (fun x : Jet × (Fibre × ℝ) ↦
  Coefficients.jointPrincipal (readParam B) endClock Pjet (pt x))
local notation "GF" B:max => (fun x : Jet × (Fibre × ℝ) ↦
  Coefficients.jointZeroth (readParam B) endClock Pjet Fjet (pt x))

section CoreReadout

variable {B : EndBounds (D := D)} {P : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
    (E : EndEquation W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c B P)
local notation "stateAt" => StripW1p δ E.planes 4
local notation "member" σ:max => (relativeMovingTube W forward E.tube T₀ (T₀+σ))
local notation "bg" z:max =>
  ((stripMap E.features z,fderivWithin ℝ (stripMap E.features) S₀ z) : Jet)

/-- The unmasked raw equation on the represented core at the actual fixed
increment. Both variable coefficients are identified on the entire strip. -/
private theorem fixedIncrement_coreReadout {x : stateAt} (hx : x ∈ E.tube.core)
    {σ : ℝ} (hσ : σ ∈ Ioo (-1 : ℝ) 1)
    (hdom : ∀ z ∈ openStrip,
      E.tube.fullBoundedValue x z ∈ ball (0 : Fibre) B.radius ∧
      (bg z,E.tube.fullBoundedValue x z) ∈ domain (Read B) (ambientSphereOpen (D := D))) :
    (E.sectionMap (x,σ) : Point → Fibre) =ᵐ[ν] fun z ↦
      (x.val z).2.1 +
      (GP B) (bg z,E.tube.fullBoundedValue x z,σ) (x.val z).2.2 +
      Real.exp (δ * |z.1|) • (GF B) (bg z,E.tube.fullBoundedValue x z,σ) := by
  have hT : T₀+σ ∈ Ioo (T₀-1) (T₀+1) := by
    obtain ⟨hl,hr⟩ := hσ
    constructor <;> linarith
  obtain ⟨ξ,hξ,hj⟩ := E.tube.core_realized hx
  have hx' : x ∈ (member σ).core := by
    rw [relativeMovingTube_core]
    exact hx
  filter_upwards [full_measure_strip,E.residual x hx σ hσ,hj] with z hz hres hraw
  have hv := E.tube.fullBoundedValue_smooth ξ x hξ hj (Ioo_subset_Icc_self hz)
  obtain ⟨hG,hF⟩ := EndEquation.increment_match W forward j₀ j₁ K₀ T₀ δ
    Kplus Kminus bplus bminus c E hz hT (hdom z hz).1 (hdom z hz).2
  rw [hv] at hG hF
  dsimp only at hG hF
  have hphys := (member σ).frame_continuationResidual_eq_coefficients
    (Datum (T₀+σ)) (b := x) hx' ξ hξ hj hz
  change E.sectionMap (x,σ) z = _
  rw [hres,hraw,hv,hG,hF,hphys]
  simp [stripJet,smul_add]

end CoreReadout

open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

variable {f g : C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {U₀ : ℝ → C(ChordInterval × ChordInterval,CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {r₀ : ℝ → ℝ}
  {X : EndFamilyAt W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c f g U₀ r₀}
  {V : (ℝ × ℝ) → ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2))) ≃L[ℝ]
    ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) × (D → EuclideanSpace ℝ (Fin 2)))}
  {J₀ : InteriorPhaseTest ((ℂ × (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ×
      (D → EuclideanSpace ℝ (Fin 2)))}
  {side : Bool} {M : ℝ}
  (Q : EndTail W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c X V J₀ side M)

/-- Every sufficiently late correction of the same held tail solves the
original weak equation at its own physical neck and retained parameter.
No smoothness or geometric solution is assumed for that correction. -/
theorem EndTail.eventually_weakEquation_at_actual_increment
    (hform : form.IsNondegenerate) (hδ : 0 ≤ δ) :
    ∀ᶠ R in atTop, ∀ h : Q.start ≤ R,
      let E := X.equation R (Q.start_le.trans h)
      let b := (Q.state R h).1
      let σ := (Q.state R h).2
      let S := relativeMovingTube W forward E.tube T₀ (T₀+σ)
      ∀ᵐ z ∂ν, let ξ := S.fullBoundedValue b z
        SpatialStripTube.coordinateWeakDerivative b z (1,0) +
          S.continuationPrincipalInFrame (Datum (T₀+σ)) z ξ
            (SpatialStripTube.coordinateWeakDerivative b z (0,1)) +
          S.continuationZerothResidualInFrame (Datum (T₀+σ)) z ξ = 0 := by
  obtain ⟨U,r,hU,hKU,hr,hrB,hDom,hG,hF⟩ :=
    increment_coefficients W forward T₀ Kplus Kminus bplus bminus c X.bounds hform
  obtain ⟨C,hC,hC'⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (E := Fibre) («I» := I) (M := Target) δ hδ
  filter_upwards [Q.small (min (r/C) r) (lt_min (div_pos hr hC) hr)] with R hsmall h
  let B := X.bounds
  let E := X.equation R (Q.start_le.trans h)
  let State := StripW1p δ E.planes 4
  let b : State := (Q.state R h).1
  let σ := (Q.state R h).2
  let S := relativeMovingTube W forward E.tube T₀ (T₀+σ)
  let bg (z : Point) : Jet :=
    (stripMap E.features z,fderivWithin ℝ (stripMap E.features) S₀ z)
  obtain ⟨hb,hσ,_phase,_,_,hCorr⟩ := Q.corrected R h
  have hT : T₀+σ ∈ Ioo (T₀-1) (T₀+1) := by
    have hs : σ ∈ Ioo (-1 : ℝ) 1 := hσ
    obtain ⟨hl,hu⟩ := hs
    constructor <;> linarith
  have hσr : ‖σ‖ < r := (norm_snd_le (Q.state R h)).trans_lt
    ((hsmall h).trans_le (min_le_right _ _))
  have hbr : C * ‖b‖ < r := by
    have h' : ‖b‖ < r / C := (norm_fst_le (Q.state R h)).trans_lt
      ((hsmall h).trans_le (min_le_left _ _))
    exact (lt_div_iff₀' hC).mp h'
  let aperture := E.tube.fullBoundedValue ⁻¹' ball (0 : Point →ᵇ Fibre) r
  have haOpen : IsOpen aperture := isOpen_ball.preimage E.tube.fullBoundedValue.continuous
  have hbA : b ∈ aperture := mem_ball_zero_iff.mpr
    ((E.tube.fullBoundedValue.le_of_opNorm_le (hC' E.planes E.tube) b).trans_lt hbr)
  have h0A : (0 : State) ∈ aperture := by
    change E.tube.fullBoundedValue 0 ∈ ball 0 r
    rw [map_zero]
    exact mem_ball_self hr
  have hval {y : State} (hy : y ∈ aperture) (z : Point) :
      E.tube.fullBoundedValue y z ∈ ball (0 : Fibre) r := by
    have hy' : ‖E.tube.fullBoundedValue y‖ < r := mem_ball_zero_iff.mp hy
    exact mem_ball_zero_iff.mpr
      (((E.tube.fullBoundedValue y).norm_coe_le_norm z).trans_lt hy')
  have hbg (z : Point) (hz : z ∈ openStrip) : bg z ∈ U :=
    hKU (EndEquation.increment_background W forward j₀ j₁ K₀ T₀ δ
      Kplus Kminus bplus bminus c E z (Ioo_subset_Icc_self hz))
  have hdom {y : State} (hy : y ∈ aperture) (z : Point) (hz : z ∈ openStrip) :
      E.tube.fullBoundedValue y z ∈ ball (0 : Fibre) B.radius ∧
      (bg z,E.tube.fullBoundedValue y z) ∈ domain (Read B) (ambientSphereOpen (D := D)) :=
    ⟨ball_subset_ball hrB (hval hy z),hDom ⟨hbg z hz,hval hy z⟩⟩
  let Fσ (p : Jet × Fibre) : Fibre := (GF B) (p.1,p.2,σ)
  let Gσ (p : Jet × Fibre) : Fibre →L[ℝ] Fibre := (GP B) (p.1,p.2,σ)
  let fixσ (p : Jet × Fibre) : Jet × (Fibre × ℝ) := (p.1,p.2,σ)
  have hfix : ContDiff ℝ ∞ fixσ := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hm : MapsTo fixσ (U ×ˢ ball (0 : Fibre) r) (U ×ˢ ball (0 : Fibre × ℝ) r) := by
    rintro p ⟨hp,hp'⟩
    refine ⟨hp,mem_ball_zero_iff.mpr ?_⟩
    change ‖(p.2,σ)‖ < r
    rw [Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.mp hp') hσr
  have hFσ : ContDiffOn ℝ ∞ Fσ (U ×ˢ ball (0 : Fibre) r) := hF.comp hfix.contDiffOn hm
  have hGσ : ContDiffOn ℝ ∞ Gσ (U ×ˢ ball (0 : Fibre) r) := hG.comp hfix.contDiffOn hm
  have hHσ : ContDiffOn ℝ ∞ (fiberHadamardFactor Fσ) (U ×ˢ ball (0 : Fibre) r) :=
    contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball _ _) (mem_ball_self hr) hFσ
  let sectionσ (y : State) : Y := E.sectionMap (y,σ)
  let L : State →L[ℝ] StripLp (E := Fibre × Fibre × Fibre) 4 :=
    (StripW1p δ E.planes 4).subtypeL
  let w (z : Point) : State →L[ℝ] Fibre :=
    (BoundedContinuousFunction.evalCLM ℝ z).comp E.tube.fullBoundedValue
  let G (z : Point) (v : Fibre) : Fibre × Fibre × Fibre →L[ℝ] Fibre :=
    spatialJetCoefficient Gσ (fiberHadamardFactor Fσ) (bg z,v)
  have hread {y : State} (hy : y ∈ E.tube.core) (hyA : y ∈ aperture) :
      (sectionσ y : Point → Fibre) =ᵐ[ν] fun z ↦
        (y.val z).2.1 + Gσ (bg z,w z y) (y.val z).2.2 +
          Real.exp (δ * |z.1|) • Fσ (bg z,w z y) :=
    fixedIncrement_coreReadout W forward j₀ j₁ K₀ T₀ δ Kplus Kminus bplus bminus c E
      hy hσ (hdom hyA)
  have hOffset : (sectionσ 0 : Point → Fibre) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) • Fσ (bg z,0) := by
    have hzVal : (((0 : State).val) : Point → Fibre × Fibre × Fibre) =ᵐ[ν] 0 :=
      Lp.coeFn_zero (E := Fibre × Fibre × Fibre) (p := 4) (μ := ν)
    filter_upwards [hread E.tube.zero_mem_core h0A,hzVal] with z hz hv
    rw [hz,hv]
    simp
  have hweight {y : State} (hy : y ∈ aperture) {z : Point} (hz : z ∈ openStrip)
      (hv : E.tube.fullBoundedValue y z = Real.exp (-δ * |z.1|) • (y.val z).1) :
      fiberHadamardFactor Fσ (bg z,w z y) (y.val z).1 =
        Real.exp (δ * |z.1|) • (Fσ (bg z,w z y) - Fσ (bg z,0)) := by
    have hdiff := sub_eq_fiberHadamardFactor_apply isOpen_ball (convex_ball _ _)
      (mem_ball_self hr) hFσ (hbg z hz) (hval hy z)
    change Fσ (bg z,w z y) - Fσ (bg z,0) =
      fiberHadamardFactor Fσ (bg z,w z y) (w z y) at hdiff
    have hcancel : Real.exp (δ * |z.1|) • (w z y) = (y.val z).1 := by
      change Real.exp (δ * |z.1|) • E.tube.fullBoundedValue y z = _
      rw [hv]
      simp only [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
    rw [hdiff,← map_smul,hcancel]
  have hclose : b ∈ closure (E.tube.core ∩ aperture) := by
    refine _root_.mem_closure_iff.2 ?_
    intro N hN hn
    obtain ⟨y,⟨hy,hy'⟩,hmem⟩ := _root_.mem_closure_iff.mp
      (E.tube.region_subset_closure_core hb) (N ∩ aperture) (hN.inter haOpen) ⟨hn,hbA⟩
    exact ⟨y,hy,hmem,hy'⟩
  have hfactor : Factors sectionσ L w G b := by
    apply close_factor sectionσ L w G hclose
    · have hc : ContinuousAt E.sectionMap (b,σ) := E.smooth.continuousOn.continuousAt
        ((E.tube.region_isOpen.prod isOpen_univ).mem_nhds ⟨hb,mem_univ _⟩)
      exact hc.comp (f := fun y : State ↦ (y,σ)) (x := b)
        (continuous_id.prodMk continuous_const).continuousAt
    · filter_upwards [full_measure_strip] with z hz
      have ht : ContinuousAt (spatialJetCoefficient Gσ (fiberHadamardFactor Fσ))
          (bg z,w z b) :=
        (continuousOn_spatialJetCoefficient hGσ.continuousOn hHσ.continuousOn).continuousAt
          ((hU.prod isOpen_ball).mem_nhds ⟨hbg z hz,hval hbA z⟩)
      exact ht.comp (f := fun p : Fibre ↦ (bg z,p)) (x := w z b)
        (continuous_const.prodMk continuous_id).continuousAt
    · rintro y ⟨hy,hyA⟩
      filter_upwards [full_measure_strip,hread hy hyA,hOffset,E.tube.fullBoundedValue_ae y]
        with z hz hy' h₀ hv
      change sectionσ y z - sectionσ 0 z =
        spatialJetCoefficient Gσ (fiberHadamardFactor Fσ) (bg z,w z y) (y.val z)
      rw [hy',h₀,spatialJetCoefficient_apply,hweight hyA hz hv,smul_sub]
      abel
  have hZero : sectionσ b = 0 := hCorr.2.1
  change ∀ᵐ z ∂ν, let ξ := S.fullBoundedValue b z
    SpatialStripTube.coordinateWeakDerivative b z (1,0) +
      S.continuationPrincipalInFrame (Datum (T₀+σ)) z ξ
        (SpatialStripTube.coordinateWeakDerivative b z (0,1)) +
      S.continuationZerothResidualInFrame (Datum (T₀+σ)) z ξ = 0
  filter_upwards [full_measure_strip,hfactor,hOffset,E.tube.fullBoundedValue_ae b,
    Lp.coeFn_zero (E := Fibre) (p := 4) (μ := ν)] with z hz hfac h₀ hv hzero
  change sectionσ b z - sectionσ 0 z =
    spatialJetCoefficient Gσ (fiberHadamardFactor Fσ) (bg z,w z b) (b.val z) at hfac
  rw [spatialJetCoefficient_apply,hweight hbA hz hv] at hfac
  have he : sectionσ b z =
      (b.val z).2.1 + Gσ (bg z,w z b) (b.val z).2.2 +
        Real.exp (δ * |z.1|) • Fσ (bg z,w z b) := by
    calc
      sectionσ b z = sectionσ b z - sectionσ 0 z + sectionσ 0 z := (sub_add_cancel _ _).symm
      _ = _ := by rw [hfac,h₀,smul_sub]; abel
  rw [hZero,hzero,Pi.zero_apply] at he
  have hMul : Real.exp (-δ * |z.1|) * Real.exp (δ * |z.1|) = 1 := by
    rw [← Real.exp_add,show -δ * |z.1| + δ * |z.1| = 0 by ring,Real.exp_zero]
  have heq : SpatialStripTube.coordinateWeakDerivative b z (1,0) +
      Gσ (bg z,w z b) (SpatialStripTube.coordinateWeakDerivative b z (0,1)) +
      Fσ (bg z,w z b) = 0 := by
    simpa only [SpatialStripTube.coordinateWeakDerivative,smul_apply,jetDerivativeL_apply,
      one_smul,zero_smul,add_zero,zero_add,smul_add,map_smul,smul_smul,hMul,smul_zero]
      using (congrArg (fun a : Fibre ↦ Real.exp (-δ * |z.1|) • a) he).symm
  obtain ⟨hGz,hFz⟩ := EndEquation.increment_match W forward j₀ j₁ K₀ T₀ δ
    Kplus Kminus bplus bminus c E hz hT (hdom hbA z hz).1 (hdom hbA z hz).2
  change SpatialStripTube.coordinateWeakDerivative b z (1,0) +
      (GP B) (bg z,E.tube.fullBoundedValue b z,σ)
        (SpatialStripTube.coordinateWeakDerivative b z (0,1)) +
      (GF B) (bg z,E.tube.fullBoundedValue b z,σ) = 0 at heq
  rw [hGz,hFz] at heq
  change SpatialStripTube.coordinateWeakDerivative b z (1,0) +
      S.continuationPrincipalInFrame (Datum (T₀+σ)) z (S.fullBoundedValue b z)
        (SpatialStripTube.coordinateWeakDerivative b z (0,1)) +
      S.continuationZerothResidualInFrame (Datum (T₀+σ)) z (S.fullBoundedValue b z) = 0
  have hSame : S.fullBoundedValue = E.tube.fullBoundedValue :=
    relativeMovingTube_fullBoundedValue W forward E.tube T₀ (T₀+σ)
  rw [hSame]
  exact heq

/-- info: 'JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_weakEquation_at_actual_increment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.EndTail.eventually_weakEquation_at_actual_increment

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
