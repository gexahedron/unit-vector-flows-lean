module

public import JainFirst.Pairwise.NativeTrineRestoredEquationModel
public import JainFirst.Pairwise.NativeTrineRestoredEquationReadout
public import JainFirst.Pairwise.TrineHeightGluingSmoothOffset
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue
public import JainFirst.Pairwise.TrineHeightGluingFiniteFamily
public import JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole

/-! Parameter continuity of the literal full restored local-S equation.
Only the common neighbourhood is restricted: the datum, original positive
weight, component representatives, inverse family and selected gauges stay fixed. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.NativeTrineRestoredEquation

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "P" => TrineProduct
local notation "V" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Y" => StripLp (E := V) 4
local notation "Jet" => V × V × V
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,V) P V ∞
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
-- Cache the canonical component instances, so synthesis does not repeatedly
-- traverse the entire finite-feature product. These are the original norms.
local instance : NormedAddCommGroup TrineSpatialFeatures := inferInstance
local instance : NormedSpace ℝ TrineSpatialFeatures := inferInstance
local instance : FiniteDimensional ℝ TrineSpatialFeatures := inferInstance
local instance : NormedAddCommGroup TrineSpatialJetFeatures := inferInstance
local instance : NormedSpace ℝ TrineSpatialJetFeatures := inferInstance
local instance : FiniteDimensional ℝ TrineSpatialJetFeatures := inferInstance
local instance : NormedAddCommGroup TrineGluingMiddleJetFeatures := inferInstance
local instance : NormedSpace ℝ TrineGluingMiddleJetFeatures := inferInstance
local instance : FiniteDimensional ℝ TrineGluingMiddleJetFeatures := inferInstance
local instance : ProperSpace TrineGluingWholeFeatures := FiniteDimensional.proper ℝ _
local instance : ProperSpace V := FiniteDimensional.proper ℝ _

/-- Restrict a jointly continuous family to its parameter subtype and
replace it by the same values. This uses only product topologies. -/
private theorem continuousOn_subtype_prod_of_eq
    {A₀ X₀ Y₀ : Type} [TopologicalSpace A₀] [TopologicalSpace X₀] [TopologicalSpace Y₀]
    (f : A₀ → X₀ → Y₀) (J : Set A₀) (K : Set X₀)
    (hf : ContinuousOn (fun p : A₀ × X₀ ↦ f p.1 p.2) (J ×ˢ K))
    (g : J × X₀ → Y₀)
    (hgf : ∀ p ∈ univ ×ˢ K, g p = f p.1.val p.2) :
    ContinuousOn g (univ ×ˢ K) := by
  have hMap : Continuous (fun p : J × X₀ ↦ (p.1.val,p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hPull : ContinuousOn (fun p : J × X₀ ↦ f p.1.val p.2) (univ ×ˢ K) :=
    hf.comp hMap.continuousOn
      (fun (p : J × X₀) (hp : p ∈ univ ×ˢ K) ↦ ⟨p.1.property,hp.2⟩)
  exact hPull.congr hgf

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ V}
  {I : TrineHeightGluingInverseFamily L R ψ B}
  (S : TrineHeightGluingSplicedSourceData I) (hδ : 0 ≤ δ)

local notation "Planes" => chordSplicedPlanes D isSymplectic_trineProductForm.isNondegenerate
  ψ L.component.tube R.component.tube I.left_alignment I.right_alignment B
local notation "Packet" ℓ => TrineGluingNonlinearTubeData L.component R.component ψ B
  I.left_alignment I.right_alignment I.middle_data I.whole_data
  I.radius I.neighbourhood I.chart_radius ℓ
local notation "G" => trineSpatialGluingWholePrincipal
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "F" => trineSpatialGluingWholeResidual
  L.representative.map R.representative.map D ψ I.left_alignment I.right_alignment
local notation "background" => trineSpatialGluingWholeBackground
  L.representative R.representative L.transport R.transport
  L.component.background R.component.background
local notation "parameterBackground" => trineHeightGluingParameterBackground L R

/-- The actual completed offset section pulled back by the SAME selected
source equivalence; its offset is included, with no change of equation. -/
def restoredEquation (hδ : 0 ≤ δ) (a : Ici S.neck) (b : (S.gauges a).neighborhood)
    (C : Packet (b.val : ℝ)) (e : Y) (x : StripW1p δ (Planes a) 4) : Y :=
  C.tube.spatialOffsetSection (background b.val) I.whole_data.domain I.whole_data.domain_isOpen
    G F C.principal_smooth C.residual_smooth e (S.sourceEquiv hδ a b x)

private def dsProjection : Lp Jet 4 μ →L[ℝ] Y :=
  (((ContinuousLinearMap.fst ℝ V V).comp
    (ContinuousLinearMap.snd ℝ V (V × V))).compLpL 4 μ)
private def dtProjection : Lp Jet 4 μ →L[ℝ] Y :=
  (((ContinuousLinearMap.snd ℝ V V).comp
    (ContinuousLinearMap.snd ℝ V (V × V))).compLpL 4 μ)
private def valueProjection : Lp Jet 4 μ →L[ℝ] Y :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL 4 μ)

private def modelEquation (a : Ici S.neck) (T₀ : Packet (a : ℝ))
    (b : (S.gauges a).neighborhood) (x : StripW1p δ (Planes a) 4) : Y :=
  equation (fun b ↦ parameterBackground (b.val : ℝ))
    (valueReader (S.gauges a) T₀.tube)
    (fun b ↦ dsProjection.comp (rawReader (S.gauges a) b))
    (fun b ↦ dtProjection.comp (rawReader (S.gauges a) b))
    (fun b ↦ valueProjection.comp (rawReader (S.gauges a) b))
    (fun b ↦ I.parameterOffset L R ψ B (b.val : ℝ))
    G (fiberHadamardFactor F) I.whole_data.domain (2 * I.whole_data.radius)
    I.whole_data.principal_smooth.continuousOn
    (contDiffOn_fiberHadamardFactor I.whole_data.domain_isOpen isOpen_ball
      (convex_ball (0 : V) (2 * I.whole_data.radius))
      (mem_ball_self (mul_pos (by norm_num) I.whole_data.radius_pos))
      I.whole_data.residual_smooth).continuousOn b x

private theorem modelEquation_eq_restoredEquation
    (a : Ici S.neck) (T₀ : Packet (a : ℝ))
    (b : (S.gauges a).neighborhood) (C : Packet (b.val : ℝ)) (e : Y)
    (hOffsetCanonical : (I.parameterOffset L R ψ B (b.val : ℝ) : Point → V) =ᵐ[μ]
      fun z ↦ Real.exp (δ * |z.1|) • F (background b.val z, 0))
    (he : (e : Point → V) =ᵐ[μ]
      fun z ↦ Real.exp (δ * |z.1|) • F (background b.val z, 0))
    (x : StripW1p δ (Planes a) 4)
    (hxRegion : S.sourceEquiv hδ a b x ∈ C.tube.region)
    (hDomain : spatialGluingParameterPair (parameterBackground (b.val : ℝ))
      (valueReader (S.gauges a) T₀.tube b x) ∈
        boundedCompositionDomain
          (I.whole_data.domain ×ˢ ball (0 : V) (2 * I.whole_data.radius))) :
    modelEquation S a T₀ b x = restoredEquation S hδ a b C e x := by
  let w : StripW1p δ (Planes (b.val : ℝ)) 4 := S.sourceEquiv hδ a b x
  have hOffset : I.parameterOffset L R ψ B (b.val : ℝ) = e :=
    I.parameterOffset_eq_of_ae L R ψ B (b.val : ℝ) hOffsetCanonical e he
  have hRaw : rawReader (S.gauges a) b x = w.val := by
    rw [rawReader_eq (S.gauges a) hδ b]
    rfl
  have hDs : dsProjection (rawReader (S.gauges a) b x) =ᵐ[μ]
      fun z ↦ (w.val z).2.1 := by
    rw [hRaw]
    exact ((ContinuousLinearMap.fst ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL w.val
  have hDt : dtProjection (rawReader (S.gauges a) b x) =ᵐ[μ]
      fun z ↦ (w.val z).2.2 := by
    rw [hRaw]
    exact ((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V))).coeFn_compLpL w.val
  have hD0 : valueProjection (rawReader (S.gauges a) b x) =ᵐ[μ]
      fun z ↦ (w.val z).1 := by
    rw [hRaw]
    exact (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL w.val
  have hHadamard : ContDiffOn ℝ ∞ (fiberHadamardFactor F)
      (I.whole_data.domain ×ˢ ball (0 : V) (2 * I.whole_data.radius)) :=
    contDiffOn_fiberHadamardFactor I.whole_data.domain_isOpen isOpen_ball
      (convex_ball (0 : V) (2 * I.whole_data.radius))
      (mem_ball_self (mul_pos (by norm_num) I.whole_data.radius_pos))
      I.whole_data.residual_smooth
  have hModel := equation_ae
    (fun c : (S.gauges a).neighborhood ↦ parameterBackground (c.val : ℝ))
    (valueReader (S.gauges a) T₀.tube)
    (fun c ↦ dsProjection.comp (rawReader (S.gauges a) c))
    (fun c ↦ dtProjection.comp (rawReader (S.gauges a) c))
    (fun c ↦ valueProjection.comp (rawReader (S.gauges a) c))
    (fun c ↦ I.parameterOffset L R ψ B (c.val : ℝ))
    G (fiberHadamardFactor F) I.whole_data.domain (2 * I.whole_data.radius)
    I.whole_data.principal_smooth.continuousOn hHadamard.continuousOn b x hDomain
  change modelEquation S a T₀ b x =ᵐ[μ] fun z ↦
    I.parameterOffset L R ψ B (b.val : ℝ) z +
      dsProjection (rawReader (S.gauges a) b x) z +
      G (parameterBackground (b.val : ℝ) z, valueReader (S.gauges a) T₀.tube b x z)
        (dtProjection (rawReader (S.gauges a) b x) z) +
      fiberHadamardFactor F
        (parameterBackground (b.val : ℝ) z, valueReader (S.gauges a) T₀.tube b x z)
        (valueProjection (rawReader (S.gauges a) b x) z) at hModel
  have hSection := C.tube.spatialOffsetSection_ae
    (background (b.val : ℝ)) I.whole_data.domain I.whole_data.domain_isOpen
    G F C.principal_smooth C.residual_smooth e he C.background_mem w hxRegion
  have hNative : restoredEquation S hδ a b C e x =ᵐ[μ] fun z ↦
      (w.val z).2.1 + G (background b.val z,C.tube.fullBoundedValue w z) (w.val z).2.2 +
        Real.exp (δ * |z.1|) • F (background b.val z,C.tube.fullBoundedValue w z) := by
    simpa only [restoredEquation] using hSection
  have hValue := valueReader_ae (S.gauges a) T₀.tube hδ b C.tube x
  apply Lp.ext
  filter_upwards [hModel, hNative, hValue, hDs, hDt, hD0,
    C.tube.fullBoundedValue_ae w, he, Floer.openStrip_ae]
    with z hModelz hNativez hValuez hDsz hDtz hD0z hUnweight hCentre hz
  change C.tube.fullBoundedValue w z = _ at hValuez
  let v := C.tube.fullBoundedValue w z
  have hv : v ∈ ball (0 : V) C.tube.radius := by
    dsimp only [v]
    rw [C.tube.fullBoundedValue_apply]
    exact C.tube.value_ball hxRegion _
  have hFv := sub_eq_fiberHadamardFactor_apply isOpen_ball
    (convex_ball (0 : V) C.tube.radius) (mem_ball_self C.tube.radius_pos)
    C.residual_smooth (C.background_mem (subset_closure (mem_range_self z))) hv
  have hMul : Real.exp (δ * |z.1|) * Real.exp (-δ * |z.1|) = 1 := by
    rw [← Real.exp_add,show δ * |z.1| + -δ * |z.1| = 0 by ring,Real.exp_zero]
  have hRead : fiberHadamardFactor F (background b.val z,v) (w.val z).1 =
      Real.exp (δ * |z.1|) • (F (background b.val z,v) - F (background b.val z,0)) := by
    rw [hFv]
    change v = _ at hUnweight
    rw [hUnweight,map_smul,smul_smul,hMul,one_smul]
  dsimp only [v] at hRead
  rw [hModelz,hNativez,hDsz,hDtz,hD0z,
    trineHeightGluingParameterBackground_eq_on L R (b.val : ℝ) (Ioo_subset_Icc_self hz),
    ← hValuez,hOffset,hCentre,hRead,smul_sub]
  abel

/-- Joint coefficient continuity for the literal model, separated from
construction of the one radius shared by every base neck. -/
private theorem modelEquation_continuousOn (a : Ici S.neck) (T₀ : Packet (a : ℝ))
    (J : Set (S.gauges a).neighborhood) (ρ : ℝ)
    (hBackground : Continuous (fun b : (S.gauges a).neighborhood ↦
      parameterBackground (b.val : ℝ)))
    (hOff : ContinuousOn (fun b : (S.gauges a).neighborhood ↦
      I.parameterOffset L R ψ B (b.val : ℝ)) J)
    (hDomain : ∀ b ∈ J, ∀ x ∈ closedBall (0 : StripW1p δ (Planes a) 4) ρ,
      spatialGluingParameterPair (parameterBackground (b.val : ℝ))
        (valueReader (S.gauges a) T₀.tube b x) ∈
      boundedCompositionDomain
        (I.whole_data.domain ×ˢ ball (0 : V) (2 * I.whole_data.radius))) :
    ContinuousOn (fun p : (S.gauges a).neighborhood × StripW1p δ (Planes a) 4 ↦
      modelEquation S a T₀ p.1 p.2) (J ×ˢ closedBall 0 ρ) := by
  let A := (S.gauges a).neighborhood
  let X := StripW1p δ (Planes a) 4
  let _ : NormedAddCommGroup Jet := inferInstance
  let _ : NormedSpace ℝ Jet := inferInstance
  let _ : NormedAddCommGroup (Lp Jet 4 μ) := inferInstance
  let _ : NormedSpace ℝ (Lp Jet 4 μ) := inferInstance
  let _ : NormedAddCommGroup X := inferInstance
  let _ : NormedSpace ℝ X := inferInstance
  have hHadamard := contDiffOn_fiberHadamardFactor I.whole_data.domain_isOpen isOpen_ball
    (convex_ball (0 : V) (2 * I.whole_data.radius))
    (mem_ball_self (mul_pos (by norm_num : (0 : ℝ) < 2) I.whole_data.radius_pos))
    I.whole_data.residual_smooth
  have hRaw := continuous_rawReader (S.gauges a) (δ := δ)
  have hDs : Continuous (fun b : A ↦ dsProjection.comp (rawReader (S.gauges a) b)) :=
    continuous_const.clm_comp hRaw
  have hDt : Continuous (fun b : A ↦ dtProjection.comp (rawReader (S.gauges a) b)) :=
    continuous_const.clm_comp hRaw
  have hD0 : Continuous (fun b : A ↦ valueProjection.comp (rawReader (S.gauges a) b)) :=
    continuous_const.clm_comp hRaw
  exact
    continuousOn_equation (fun b : A ↦ parameterBackground (b.val : ℝ))
      (valueReader (S.gauges a) T₀.tube)
      (fun b ↦ dsProjection.comp (rawReader (S.gauges a) b))
      (fun b ↦ dtProjection.comp (rawReader (S.gauges a) b))
      (fun b ↦ valueProjection.comp (rawReader (S.gauges a) b))
      (fun b ↦ I.parameterOffset L R ψ B (b.val : ℝ)) G (fiberHadamardFactor F)
      I.whole_data.domain (2 * I.whole_data.radius) I.whole_data.domain_isOpen
      I.whole_data.principal_smooth hHadamard J (closedBall 0 ρ)
      hBackground.continuousOn (continuous_valueReader (S.gauges a) T₀.tube).continuousOn
      hDs.continuousOn hDt.continuousOn hD0.continuousOn hOff hDomain

/-- Operator-norm continuity of the SAME raw source reader. The canonical
carrier instances are cached only inside this norm-continuity proof. -/
private theorem continuous_norm_rawReader (a : Ici S.neck) :
    Continuous (fun b : (S.gauges a).neighborhood ↦
      ‖rawReader (S.gauges a) (δ := δ) b‖) := by
  let X := StripW1p δ (Planes a) 4
  let _ : NormedAddCommGroup Jet := inferInstance
  let _ : NormedSpace ℝ Jet := inferInstance
  let _ : NormedAddCommGroup (Lp Jet 4 μ) := inferInstance
  let _ : NormedSpace ℝ (Lp Jet 4 μ) := inferInstance
  let _ : NormedAddCommGroup X := inferInstance
  let _ : NormedSpace ℝ X := inferInstance
  exact (continuous_norm : Continuous (fun f : X →L[ℝ] Lp Jet 4 μ ↦ ‖f‖)).comp
    (continuous_rawReader (S.gauges a) (δ := δ))

/-- Operator-norm continuity of the SAME surrogate value reader, with
canonical carrier instances scoped only to this auxiliary proof. -/
private theorem continuous_norm_valueReader (a : Ici S.neck) (T₀ : Packet (a : ℝ)) :
    Continuous (fun b : (S.gauges a).neighborhood ↦
      ‖valueReader (S.gauges a) T₀.tube b‖) := by
  let X := StripW1p δ (Planes a) 4
  let _ : NormedAddCommGroup Jet := inferInstance
  let _ : NormedSpace ℝ Jet := inferInstance
  let _ : NormedAddCommGroup (Lp Jet 4 μ) := inferInstance
  let _ : NormedSpace ℝ (Lp Jet 4 μ) := inferInstance
  let _ : NormedAddCommGroup X := inferInstance
  let _ : NormedSpace ℝ X := inferInstance
  let _ : NormedAddCommGroup (Point →ᵇ V) := inferInstance
  let _ : NormedSpace ℝ (Point →ᵇ V) := inferInstance
  exact (continuous_norm : Continuous (fun f : X →L[ℝ] (Point →ᵇ V) ↦ ‖f‖)).comp
    (continuous_valueReader (S.gauges a) T₀.tube)

/-- Transfer model continuity to EVERY literal original packet and
physical offset on the same parameter neighbourhood and source ball. -/
private theorem restoredEquation_continuousOn_of_model (hδ : 0 ≤ δ)
    (a : Ici S.neck) (T₀ : Packet (a : ℝ))
    (J : Set (S.gauges a).neighborhood) (ρ : ℝ)
    (hModel : ContinuousOn (fun p : (S.gauges a).neighborhood × StripW1p δ (Planes a) 4 ↦
      modelEquation S a T₀ p.1 p.2) (J ×ˢ closedBall 0 ρ))
    (hOffsetAE : ∀ b ∈ J,
      (I.parameterOffset L R ψ B (b.val : ℝ) : Point → V) =ᵐ[μ]
        fun z ↦ Real.exp (δ * |z.1|) • F (background b.val z,0))
    (hRegion : ∀ b ∈ J, ∀ C : Packet (b.val : ℝ),
      ∀ x ∈ closedBall (0 : StripW1p δ (Planes a) 4) ρ,
        S.sourceEquiv hδ a b x ∈ C.tube.region)
    (hDomain : ∀ b ∈ J, ∀ x ∈ closedBall (0 : StripW1p δ (Planes a) 4) ρ,
      spatialGluingParameterPair (parameterBackground (b.val : ℝ))
        (valueReader (S.gauges a) T₀.tube b x) ∈
      boundedCompositionDomain
        (I.whole_data.domain ×ˢ ball (0 : V) (2 * I.whole_data.radius))) :
    ∀ (C : ∀ b : J, Packet (b.val.val : ℝ)) (e : J → Y),
      (∀ b : J, (e b : Point → V) =ᵐ[μ]
        fun z ↦ Real.exp (δ * |z.1|) • F (background b.val.val z,0)) →
      ContinuousOn (fun p : J × StripW1p δ (Planes a) 4 ↦
        restoredEquation S hδ a p.1.val (C p.1) (e p.1) p.2)
        (univ ×ˢ closedBall 0 ρ) := by
  let X := StripW1p δ (Planes a) 4
  intro C e he
  refine continuousOn_subtype_prod_of_eq
    (fun b x ↦ modelEquation S a T₀ b x) J (closedBall (0 : X) ρ) hModel
    (fun p : J × X ↦ restoredEquation S hδ a p.1.val (C p.1) (e p.1) p.2) ?_
  intro p hp
  exact (modelEquation_eq_restoredEquation S hδ a T₀ p.1.val (C p.1) (e p.1)
    (hOffsetAE p.1.val p.1.property) (he p.1) p.2
    (hRegion p.1.val p.1.property (C p.1) p.2 hp.2)
    (hDomain p.1.val p.1.property p.2 hp.2)).symm


/-- At the base neck the SAME raw source reader is the isometric
subtype inclusion, so its operator norm is at most one. -/
private theorem rawReader_base_norm_le (hδ : 0 ≤ δ) (a : Ici S.neck) :
    ‖rawReader (S.gauges a) (δ := δ) ⟨a, (S.gauges a).base_mem⟩‖ ≤ 1 := by
  have hRaw : rawReader (S.gauges a) (δ := δ) ⟨a, (S.gauges a).base_mem⟩ =
      (StripW1p δ (Planes a) 4).subtypeL := by
    rw [rawReader_eq (S.gauges a) hδ ⟨a, (S.gauges a).base_mem⟩,
      (S.gauges a).sourceEquiv_base δ hδ 4]
    exact ContinuousLinearMap.comp_id _
  rw [hRaw]
  exact Submodule.norm_subtypeL_le _

/-- The SAME chosen fibre gauge is the identity at the base neck.
Its surrogate value reader is therefore the original base tube reader. -/
private theorem valueReader_base (a : Ici S.neck) (T₀ : Packet (a : ℝ)) :
    valueReader (S.gauges a) T₀.tube ⟨a, (S.gauges a).base_mem⟩ =
      T₀.tube.fullBoundedValue := by
  apply ContinuousLinearMap.ext
  intro x
  apply BoundedContinuousFunction.ext
  intro z
  change BoundedContinuousFunction.applyCLM
    ((S.gauges a).forwardField ⟨a, (S.gauges a).base_mem⟩)
    (T₀.tube.fullBoundedValue x) z = T₀.tube.fullBoundedValue x z
  rw [BoundedContinuousFunction.applyCLM_apply,
    (S.gauges a).forward_apply ⟨a, (S.gauges a).base_mem⟩ z,
    (S.gauges a).base_forward]
  exact one_apply_eq_self _

/-- The domain and literal original equation, stated without a chosen
packet or any continuity assumption on a choice of tubes or offsets. -/
def LocalEquationContinuity (hδ : 0 ≤ δ) (ρ : ℝ) (a : Ici S.neck) : Prop :=
  ∃ (J : Set (S.gauges a).neighborhood), IsOpen J ∧
    ⟨a,(S.gauges a).base_mem⟩ ∈ J ∧
    (∀ b ∈ J, Nonempty (Packet (b.val : ℝ))) ∧
    (∀ b ∈ J, ∀ C : Packet (b.val : ℝ),
      ∀ x ∈ closedBall (0 : StripW1p δ (Planes a) 4) ρ,
        S.sourceEquiv hδ a b x ∈ C.tube.region) ∧
    ∀ (C : ∀ b : J, Packet (b.val.val : ℝ)) (e : J → Y),
      (∀ b : J, (e b : Point → V) =ᵐ[μ]
        fun z ↦ Real.exp (δ * |z.1|) • F (background b.val.val z,0)) →
      ContinuousOn (fun p : J × StripW1p δ (Planes a) 4 ↦
        restoredEquation S hδ a p.1.val (C p.1) (e p.1) p.2)
        (univ ×ˢ closedBall 0 ρ)

/-- The literal full restored equation is jointly continuous on one
common fixed ball near every sufficiently late base neck, for EVERY
choice of actual packet and actual offset. No new inverse bound enters. -/
theorem exists_continuous_restoredEquation_ray
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    ∃ N ≥ S.neck, ∃ ρ > (0 : ℝ),
      ∀ a : Ici S.neck, N ≤ (a : ℝ) → LocalEquationContinuity S hδ ρ a := by
  obtain ⟨nB,hnB⟩ := eventually_atTop.1 (I.eventually_parameterBackground_domain L R ψ B)
  obtain ⟨nI,hnI⟩ := eventually_atTop.1 I.eventual_inverse
  obtain ⟨nO,hOffset,hOffsetAE⟩ := I.exists_smooth_parameterOffset_ray L R ψ B
  obtain ⟨Cvalue,hCvalue,hValueBound⟩ :=
    SpatialStripTube.exists_uniform_spatialStripTube_value_norm (I := I₃) (M := P) δ hδ
  let ρ := min (I.radius / (4 * (Cvalue + 1)))
    (I.whole_data.radius / (Cvalue + 1))
  have hCplus : 0 < Cvalue + 1 := by linarith
  have hρ : 0 < ρ := lt_min
    (div_pos I.radius_pos (mul_pos (by norm_num) hCplus))
    (div_pos I.whole_data.radius_pos hCplus)
  have hρRadius : 4 * (Cvalue + 1) * ρ ≤ I.radius := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hCplus)).mp
      (min_le_left (I.radius / (4 * (Cvalue + 1)))
        (I.whole_data.radius / (Cvalue + 1)))
    change ρ * (4 * (Cvalue + 1)) ≤ I.radius at h
    nlinarith
  have hρWhole : (Cvalue + 1) * ρ ≤ I.whole_data.radius := by
    have h := (le_div_iff₀ hCplus).mp
      (min_le_right (I.radius / (4 * (Cvalue + 1)))
        (I.whole_data.radius / (Cvalue + 1)))
    change ρ * (Cvalue + 1) ≤ I.whole_data.radius at h
    nlinarith
  let cut := max nB (max nI nO)
  let N := max S.neck cut + 1
  have hStart : S.neck ≤ N := (le_max_left S.neck cut).trans (by dsimp [N]; linarith)
  refine ⟨N,hStart,ρ,hρ,?_⟩
  intro a ha
  have hCut : cut < (a : ℝ) :=
    (le_max_right S.neck cut).trans_lt ((lt_add_one (max S.neck cut)).trans_le ha)
  have hBcut : nB ≤ cut := le_max_left _ _
  have hIcut : nI ≤ cut := (le_max_left nI nO).trans (le_max_right _ _)
  have hOcut : nO ≤ cut := (le_max_right nI nO).trans (le_max_right _ _)
  obtain ⟨T₀⟩ := (hnI a (hIcut.trans hCut.le)).1
  let A := (S.gauges a).neighborhood
  let X := StripW1p δ (Planes a) 4
  let base : A := ⟨a,(S.gauges a).base_mem⟩
  have hReal : Continuous (fun b : A ↦ (b.val : ℝ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  have hRawBase : ‖rawReader (S.gauges a) (δ := δ) base‖ < 2 :=
    (rawReader_base_norm_le S hδ a).trans_lt (by norm_num)
  have hValueBase : ‖valueReader (S.gauges a) T₀.tube base‖ < Cvalue + 1 := by
    change ‖valueReader (S.gauges a) T₀.tube ⟨a,(S.gauges a).base_mem⟩‖ < _
    rw [valueReader_base S a T₀]
    exact (hValueBound (Planes a) T₀.tube).trans_lt (by linarith)
  let J₀ : Set A := {b | ‖rawReader (S.gauges a) (δ := δ) b‖ < 2 ∧
    ‖valueReader (S.gauges a) T₀.tube b‖ < Cvalue + 1}
  have hRawNorm : Continuous (fun b : A ↦ ‖rawReader (S.gauges a) (δ := δ) b‖) :=
    continuous_norm_rawReader S a
  have hValueNorm : Continuous (fun b : A ↦ ‖valueReader (S.gauges a) T₀.tube b‖) :=
    continuous_norm_valueReader S a T₀
  have hJ₀ : IsOpen J₀ := by
    change IsOpen ({b : A | ‖rawReader (S.gauges a) (δ := δ) b‖ < (2 : ℝ)} ∩
      {b : A | ‖valueReader (S.gauges a) T₀.tube b‖ < Cvalue + 1})
    exact (isOpen_lt hRawNorm continuous_const).inter (isOpen_lt hValueNorm continuous_const)
  let J : Set A := J₀ ∩ {b | cut < (b.val : ℝ)}
  have hJ : IsOpen J := hJ₀.inter (isOpen_lt continuous_const hReal)
  have hBaseJ : base ∈ J := ⟨⟨hRawBase,hValueBase⟩,hCut⟩
  have hValueSmall (b : A) (hb : b ∈ J) (x : X) (hx : x ∈ closedBall 0 ρ) :
      ‖valueReader (S.gauges a) T₀.tube b x‖ < 2 * I.whole_data.radius := by
    have hNorm : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.mp hx
    calc
      _ ≤ ‖valueReader (S.gauges a) T₀.tube b‖ * ‖x‖ :=
        (valueReader (S.gauges a) T₀.tube b).le_opNorm x
      _ ≤ (Cvalue + 1) * ‖x‖ := mul_le_mul_of_nonneg_right hb.1.2.le (norm_nonneg _)
      _ ≤ (Cvalue + 1) * ρ := mul_le_mul_of_nonneg_left hNorm hCplus.le
      _ ≤ I.whole_data.radius := hρWhole
      _ < 2 * I.whole_data.radius := by linarith [I.whole_data.radius_pos]
  have hDomain (b : A) (hb : b ∈ J) (x : X) (hx : x ∈ closedBall 0 ρ) :
      spatialGluingParameterPair (parameterBackground (b.val : ℝ))
        (valueReader (S.gauges a) T₀.tube b x) ∈
      boundedCompositionDomain
        (I.whole_data.domain ×ˢ ball (0 : V) (2 * I.whole_data.radius)) :=
    spatialGluingParameterPair_mem_domain
      (hnB b.val (hBcut.trans hb.2.le)).2
      (mem_ball_zero_iff.mpr (hValueSmall b hb x hx))
  have hRegion (b : A) (hb : b ∈ J) (C : Packet (b.val : ℝ))
      (x : X) (hx : x ∈ closedBall 0 ρ) : S.sourceEquiv hδ a b x ∈ C.tube.region := by
    have hRaw : ‖S.sourceEquiv hδ a b x‖ = ‖rawReader (S.gauges a) b x‖ := by
      change ‖(S.sourceEquiv hδ a b x).val‖ = _
      rw [rawReader_eq (S.gauges a) hδ b]
      rfl
    have hSmall : ‖S.sourceEquiv hδ a b x‖ ≤ 2 * ρ := by
      rw [hRaw]
      calc
        _ ≤ ‖rawReader (S.gauges a) (δ := δ) b‖ * ‖x‖ :=
          (rawReader (S.gauges a) (δ := δ) b).le_opNorm x
        _ ≤ 2 * ‖x‖ := mul_le_mul_of_nonneg_right hb.1.1.le (norm_nonneg _)
        _ ≤ 2 * ρ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (by norm_num)
    have hMagnitude : Cvalue * (2 * ρ) < I.radius := by
      nlinarith [mul_pos hCvalue hρ]
    have hValue : ‖C.tube.fullBoundedValue (S.sourceEquiv hδ a b x)‖ < I.radius := by
      calc
        _ ≤ ‖C.tube.fullBoundedValue‖ * ‖S.sourceEquiv hδ a b x‖ :=
          C.tube.fullBoundedValue.le_opNorm _
        _ ≤ Cvalue * ‖S.sourceEquiv hδ a b x‖ :=
          mul_le_mul_of_nonneg_right (hValueBound (Planes b.val) C.tube) (norm_nonneg _)
        _ ≤ Cvalue * (2 * ρ) := mul_le_mul_of_nonneg_left hSmall hCvalue.le
        _ < I.radius := hMagnitude
    rw [C.tube.region_eq_fullBoundedValue_preimage]
    exact mem_ball_zero_iff.mpr (C.radius_eq.symm ▸ hValue)
  have hBackground : Continuous (fun b : A ↦ parameterBackground (b.val : ℝ)) :=
    (continuous_trineHeightGluingParameterBackground L R ε hε hπ hH hRound).comp hReal
  have hOff : ContinuousOn (fun b : A ↦ I.parameterOffset L R ψ B (b.val : ℝ)) J :=
    hOffset.continuousOn.comp hReal.continuousOn (fun b hb ↦ hOcut.trans_lt hb.2)
  have hModel : ContinuousOn (fun p : A × X ↦ modelEquation S a T₀ p.1 p.2)
      (J ×ˢ closedBall 0 ρ) :=
    modelEquation_continuousOn S a T₀ J ρ hBackground hOff hDomain
  refine ⟨J,hJ,hBaseJ,?_,hRegion,?_⟩
  · intro b hb
    exact (hnI b.val (hIcut.trans hb.2.le)).1
  · exact restoredEquation_continuousOn_of_model S hδ a T₀ J ρ hModel
      (fun b hb ↦ hOffsetAE b.val (hOcut.trans_lt hb.2)) hRegion hDomain

/-- Restrict only the fixed source ball; retain the selected parameter
neighborhood, actual packets, offsets and source identifications. -/
private theorem localEquationContinuity_mono_radius
    (hδ : 0 ≤ δ) {ρsmall ρlarge : ℝ} (a : Ici S.neck)
    (hρ : ρsmall ≤ ρlarge) (hLocal : LocalEquationContinuity S hδ ρlarge a) :
    LocalEquationContinuity S hδ ρsmall a := by
  rcases hLocal with ⟨J, hJ, hBase, hPackets, hRegion, hContinuous⟩
  refine ⟨J, hJ, hBase, hPackets, ?_, ?_⟩
  · intro b hb C x hx
    exact hRegion b hb C x ((closedBall_subset_closedBall hρ) hx)
  · intro C e he
    apply (hContinuous C e he).mono
    exact prod_mono Subset.rfl (closedBall_subset_closedBall hρ)

/-- A single positive numerical source radius and later threshold work
for EVERY base neck of EVERY member of the complete original carrier.
The original branch data, weight and source identifications stay fixed. -/
theorem exists_finite_continuous_restoredEquation_ray
    {rate : ℝ} (A : TrineHeightGluingFiniteFamilyData D δ rate)
    [Finite (TrineHeightBrokenConfigurations D)]
    (S : ∀ b : TrineHeightBrokenConfigurations D,
      TrineHeightGluingSplicedSourceData (A.branches b).inverse)
    (hδ : 0 ≤ δ)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    ∃ N : ℝ, ∃ ρ > (0 : ℝ),
      (∀ b : TrineHeightBrokenConfigurations D, (S b).neck ≤ N) ∧
      ∀ (b : TrineHeightBrokenConfigurations D) (a : Ici (S b).neck),
        N ≤ (a : ℝ) → LocalEquationContinuity (S b) hδ ρ a := by
  classical
  let := Fintype.ofFinite (TrineHeightBrokenConfigurations D)
  have hEach : ∀ b : TrineHeightBrokenConfigurations D,
      ∃ n ≥ (S b).neck, ∃ ρ > (0 : ℝ), ∀ a : Ici (S b).neck,
        n ≤ (a : ℝ) → LocalEquationContinuity (S b) hδ ρ a := by
    intro b
    exact exists_continuous_restoredEquation_ray
      (L := (A.branches b).left) (R := (A.branches b).right)
      (ψ := (A.branches b).splice.chart) (B := (A.branches b).splice.planes)
      (I := (A.branches b).inverse) (S b) hδ ε hε hπ hH hRound
  choose n hn radius hRadius hLocal using hEach
  let thresholds : Finset ℝ := insert 0 (Finset.univ.image n)
  let radii : Finset ℝ := insert 1 (Finset.univ.image radius)
  have hThresholds : thresholds.Nonempty := Finset.insert_nonempty _ _
  have hRadii : radii.Nonempty := Finset.insert_nonempty _ _
  let N : ℝ := thresholds.max' hThresholds
  let ρ : ℝ := radii.min' hRadii
  have hρ : 0 < ρ := by
    apply (Finset.lt_min'_iff _ _).2
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · norm_num
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hr
      exact hRadius b
  have hnN (b : TrineHeightBrokenConfigurations D) : n b ≤ N :=
    Finset.le_max' thresholds _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hρb (b : TrineHeightBrokenConfigurations D) : ρ ≤ radius b :=
    Finset.min'_le radii _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  refine ⟨N, ρ, hρ, fun b ↦ (hn b).trans (hnN b), ?_⟩
  intro b a ha
  exact localEquationContinuity_mono_radius (S b) hδ a (hρb b)
    (hLocal b a ((hnN b).trans ha))

end JainFirst.Pairwise.NativeTrineRestoredEquation
