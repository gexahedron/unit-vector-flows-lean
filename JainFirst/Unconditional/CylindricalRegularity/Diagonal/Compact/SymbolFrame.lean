module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Interfaces
public import JainFirst.Pairwise.CobordismFixedBoundaryRetainedCompactReadoutAttachment
public import JainFirst.Pairwise.CobordismFixedBoundaryResidualTangent
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame

/-!
# Frame lemmas for package S2 of the diagonal split transfer (agent `ds1`)

Re-typing of the same-fibre residual computation (`retainedCompactComparisonReadout_nativeResidual_hasFDerivAt`,
stated for `NativeCylindricalEdgeFirst.data`) to any cylindrical datum `A` with `ProductNearFibre D A Q Z`:

* `mfderiv_iM_compact`: the differential of the edge-first ambient inclusion at `((b, y.1), y.2)` is the planar
  identity times the differential of the compact inclusion at `y`;
* `productNearFibre_apply`: the product structure at every point over `Z`;
* `comparisonReadout_fderiv_apply`: the horizontal derivative of the retained compact comparison readout is the
  compact horizontal derivative with zero planar part;
* `comparisonResidual_eq`: **the unprojected ambient residual of the comparison readout of `A` is, at every state
  near the centre, the embedded unprojected ambient residual of the compact readout of `Q`** (zero planar part);
* `section_timedValue`, `section_fiberDerivative`, `section_ambientZerothResidual_eq` (generic): the centre value,
  vertical frame and zeroth residual of any weighted section read from its exact background.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

/-! ## Generic: centre data of a weighted section -/

section GenericCentre

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type} [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

local instance genericCentreFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The centre value of the tube readout along the strip. -/
theorem tube_readout_centre (y : Point) :
    T.smoothReadout (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix y, 0) = i (stripMap u₀ y) := by
  have hh := (T.exact_readout (stripParameter y.1, chordParameter y.2) 0 (mem_ball_self T.radius_pos)).symm
  rw [T.center_eq] at hh
  exact hh

/-- The timed centre value of any weighted section is the strip time and the ambient centre. -/
theorem section_timedValue (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (z : Point) (hz : z ∈ closedStrip) :
    cobordismFixedBoundary_timedValue T.smoothReadout (C.background z, 0) = (z.2, i (stripMap u₀ z)) := by
  rw [C.background_exact _ hz]
  exact Prod.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one hz)) (tube_readout_centre z)

/-- The centre vertical frame of any weighted section is the frame matrix. -/
theorem section_fiberDerivative (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (z : Point) (hz : z ∈ closedStrip) :
    fiberDerivative T.smoothReadout ((C.background z).1, 0) =
      F.matrix (stripParameter z.1, chordParameter z.2) := by
  rw [C.background_exact _ hz]
  change fiberDerivative T.smoothReadout
    (cobordismFixedBoundaryFeature i u₀ F.matrix (stripParameter z.1, chordParameter z.2), 0) = _
  rw [T.center_deriv]

/-- On the open strip the ambient zeroth residual of any weighted section is the unprojected residual of the
physical readout tube, with the structure frozen at the strip time. -/
theorem section_ambientZerothResidual_eq (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u₀) closedStrip)
    (J : ℝ × W → W →L[ℝ] W) (z : Point) (hz : z ∈ openStrip) :
    cobordismFixedBoundary_ambientZerothResidual T.smoothReadout J (C.background z) =
      tubeAmbientResidual
        (fixedBoundaryPhysicalTube T.smoothReadout (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix))
        (fun a ↦ J (z.2, a)) z (1, 0) (0, 1) := by
  have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hn : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  have hχ : ContDiffAt ℝ ∞ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix) z :=
    ((contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ F hu) z hc).contDiffAt hn
  have ht : (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z).1 = z.2 :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one hc)
  rw [C.background_exact _ hc]
  change cobordismFixedBoundary_ambientZerothResidual T.smoothReadout J
    (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix z,
      fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix) closedStrip z) = _
  rw [fderivWithin_of_mem_nhds hn,
    fixedBoundaryPhysicalTube_ambientResidual_eq J z T.readout_smooth (hχ.differentiableAt (by simp)), ht]

end GenericCentre

/-! ## The edge-first ambient and its compact factor -/

local instance frameFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance frameVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance frameSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable (D : Type) [Fintype D]

local instance frameRestManifold : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "Tgt" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Cpt" => ((UnitSphere × UnitSphere) × (D → UnitSphere))
local notation "IM" => NativeCylindricalAdmissible.Model D
local notation "IE" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))
local notation "iM" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "iK" => cobordismFixedBoundary_compactProductInclusion D
local notation "σM" => NativeCylindricalAdmissible.form D
local notation "σK" => NativeCylindricalEdgeFirst.compactForm D
local notation "projC" => cobordismFixedBoundary_compactCentre D
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Vₑ" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Vₖ" => ((R² × R²) × (D → R²))
local notation "Wₑ" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Wₖ" => ((Vec3 × Vec3) × (D → Vec3))
local notation "sI" => cobordismFixedBoundary_sphereInclusion
local notation "pI" => cobordismFixedBoundary_sphereProductInclusion D

/-- Insert zero in the planar ambient coordinate. -/
def embedW : Wₖ →L[ℝ] Wₑ :=
  ((ContinuousLinearMap.inr ℝ ℂ (Vec3 × Vec3)).comp (ContinuousLinearMap.fst ℝ (Vec3 × Vec3) (D → Vec3))).prod
    (ContinuousLinearMap.snd ℝ (Vec3 × Vec3) (D → Vec3))

theorem embedW_apply (w : Wₖ) : embedW D w = ((0, w.1), w.2) := rfl

/-- Forget the planar model coordinate. -/
def projV : Vₑ →L[ℝ] Vₖ :=
  ((ContinuousLinearMap.snd ℝ ℂ (R² × R²)).comp (ContinuousLinearMap.fst ℝ (ℂ × (R² × R²)) (D → R²))).prod
    (ContinuousLinearMap.snd ℝ (ℂ × (R² × R²)) (D → R²))

theorem projV_apply (x : Vₑ) : projV D x = (x.1.2, x.2) := rfl

/-- The block endomorphism `a ⊕ S` of the edge-first model in the reassociated order. -/
def blockMap (a : ℂ →L[ℝ] ℂ) (S : Vₖ →L[ℝ] Vₖ) : Vₑ →L[ℝ] Vₑ :=
  (ContinuousLinearEquiv.prodAssoc ℝ ℂ (R² × R²) (D → R²)).symm.toContinuousLinearMap.comp
    ((a.prodMap S).comp (ContinuousLinearEquiv.prodAssoc ℝ ℂ (R² × R²) (D → R²)).toContinuousLinearMap)

theorem blockMap_apply (a : ℂ →L[ℝ] ℂ) (S : Vₖ →L[ℝ] Vₖ) (x : Vₑ) :
    blockMap D a S x = ((a x.1.1, (S (x.1.2, x.2)).1), (S (x.1.2, x.2)).2) := rfl

/-- The differential of the compact ambient inclusion, factor by factor. -/
theorem mfderiv_iK_apply (x : Cpt) (η : TangentSpace IK x) :
    mfderiv IK 𝓘(ℝ, Wₖ) iK x η =
      ((mfderiv (𝓡 2) 𝓘(ℝ, Vec3) sI x.1.1 η.1.1, mfderiv (𝓡 2) 𝓘(ℝ, Vec3) sI x.1.2 η.1.2),
        mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) pI x.2 η.2) := by
  have h₁ : ⇑iK = Prod.map ⇑(cobordismFixedBoundary_prodAmbient sI sI) ⇑pI := by
    funext y
    simp [cobordismFixedBoundary_compactProductInclusion, Prod.map]
  have h₂ : ⇑(cobordismFixedBoundary_prodAmbient sI sI) = Prod.map ⇑sI ⇑sI := by
    funext y
    simp [Prod.map]
  rw [h₁, cobordismFixedBoundary_prodDerivative, h₂, cobordismFixedBoundary_prodDerivative]

/-- The differential of the edge-first ambient inclusion, factor by factor. -/
theorem mfderiv_iM_apply (x : Tgt) (η : TangentSpace IE x) :
    mfderiv IE 𝓘(ℝ, Wₑ) iM x η =
      ((η.1.1, (mfderiv (𝓡 2) 𝓘(ℝ, Vec3) sI x.1.2.1 η.1.2.1, mfderiv (𝓡 2) 𝓘(ℝ, Vec3) sI x.1.2.2 η.1.2.2)),
        mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) pI x.2 η.2) := by
  have h₁ : ⇑iM = Prod.map ⇑(cobordismFixedBoundary_prodAmbient (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞)
      (M := ℂ)) (cobordismFixedBoundary_prodAmbient sI sI)) ⇑pI := by
    funext y
    simp [cobordismFixedBoundary_fullAmbientInclusion, Prod.map]
  have h₂ : ⇑(cobordismFixedBoundary_prodAmbient (SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ))
      (cobordismFixedBoundary_prodAmbient sI sI)) =
      Prod.map ⇑(SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ))
        ⇑(cobordismFixedBoundary_prodAmbient sI sI) := by
    funext y
    simp [Prod.map]
  have h₃ : ⇑(cobordismFixedBoundary_prodAmbient sI sI) = Prod.map ⇑sI ⇑sI := by
    funext y
    simp [Prod.map]
  have hid (p : ℂ) (a : TangentSpace 𝓘(ℝ, ℂ) p) :
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ⇑(SmoothEmbedding.id (I := 𝓘(ℝ, ℂ)) (n := ∞) (M := ℂ)) p a = a := by
    rw [SmoothEmbedding.coe_id, mfderiv_id]
    rfl
  rw [h₁, cobordismFixedBoundary_prodDerivative, h₂, cobordismFixedBoundary_prodDerivative, h₃,
    cobordismFixedBoundary_prodDerivative, hid]

/-- **The edge-first differential over a compact point.** -/
theorem mfderiv_iM_compact (b a : ℂ) (y : Cpt) (ξ : TangentSpace IK y) :
    mfderiv IE 𝓘(ℝ, Wₑ) iM ((b, y.1), y.2) ((a, ξ.1), ξ.2) =
      ((a, (mfderiv IK 𝓘(ℝ, Wₖ) iK y ξ).1), (mfderiv IK 𝓘(ℝ, Wₖ) iK y ξ).2) := by
  rw [mfderiv_iM_apply, mfderiv_iK_apply]

/-- With zero planar part the edge-first differential is the embedded compact one. -/
theorem mfderiv_iM_embed (b : ℂ) (y : Cpt) (ξ : TangentSpace IK y) :
    mfderiv IE 𝓘(ℝ, Wₑ) iM ((b, y.1), y.2) ((0, ξ.1), ξ.2) = embedW D (mfderiv IK 𝓘(ℝ, Wₖ) iK y ξ) :=
  mfderiv_iM_compact D b 0 y ξ

/-- The product structure at every point over `Z`. -/
theorem productNearFibre_apply {A : StripData σM} {Q : StripData σK} {Z : Set ℂ}
    (hSplit : ProductNearFibre D A Q Z) (t : ℝ) (y : Tgt) (hy : y.1.1 ∈ Z) (η : TangentSpace IM y) :
    A.complexStructure.tangentEndomorphism (t, y) η =
      ((Complex.I * η.1.1,
        (Q.complexStructure.tangentEndomorphism (t, (y.1.2, y.2)) (η.1.2, η.2)).1),
        (Q.complexStructure.tangentEndomorphism (t, (y.1.2, y.2)) (η.1.2, η.2)).2) :=
  hSplit t y.1.1 hy (y.1.2, y.2) η

/-! ## The retained compact comparison readout -/

section Comparison

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- The state reading of the comparison: forget the planar state coordinate. -/
def coordL : (Point × Vₑ) →L[ℝ] (Point × Vₖ) :=
  (ContinuousLinearMap.fst ℝ Point Vₑ).prod ((projV D).comp (ContinuousLinearMap.snd ℝ Point Vₑ))

theorem coordL_apply (z : Point) (x : Vₑ) : coordL D (z, x) = (z, projV D x) := rfl

/-- The planar state coordinate. -/
def planL : (Point × Vₑ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℂ (R² × R²)).comp
    ((ContinuousLinearMap.fst ℝ (ℂ × (R² × R²)) (D → R²)).comp (ContinuousLinearMap.snd ℝ Point Vₑ))

/-- The comparison readout as the planar state coordinate and the compact readout of the compact state. -/
theorem comparisonReadout_eq {k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt} {k₁ : SmoothEmbedding I₁ IK ∞ N₁ Cpt}
    {u : C(Square, Tgt)} {K : CobordismFixedBoundaryAmbientFrame iK (projC u)}
    (T : CobordismFixedBoundaryCompactTube (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) iK k₀ k₁ (projC u)
      K.matrix) (c : ℂ) :
    retainedCompactComparisonReadout D T c =
      fun p ↦ ((c + planL D p, (fixedBoundaryPhysicalTube T.smoothReadout
          (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix) (coordL D p)).1),
        (fixedBoundaryPhysicalTube T.smoothReadout
          (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix) (coordL D p)).2) := by
  rfl

/-- The comparison readout has the derivative: planar part of the state, compact derivative of the compact state. -/
theorem comparisonReadout_hasFDerivAt {k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt}
    {k₁ : SmoothEmbedding I₁ IK ∞ N₁ Cpt} {u : C(Square, Tgt)}
    {K : CobordismFixedBoundaryAmbientFrame iK (projC u)}
    (T : CobordismFixedBoundaryCompactTube (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) iK k₀ k₁ (projC u)
      K.matrix) (c : ℂ) (p : Point × Vₑ) {L : (Point × Vₖ) →L[ℝ] Wₖ}
    (hR : HasFDerivAt (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix)) L (coordL D p)) :
    HasFDerivAt (retainedCompactComparisonReadout D T c)
      (((planL D).prod ((ContinuousLinearMap.fst ℝ (Vec3 × Vec3) (D → Vec3)).comp (L.comp (coordL D)))).prod
        ((ContinuousLinearMap.snd ℝ (Vec3 × Vec3) (D → Vec3)).comp (L.comp (coordL D)))) p := by
  have hf := hR.comp p (coordL D).hasFDerivAt
  have hp : HasFDerivAt (fun q ↦ c + planL D q) (planL D) p := (planL D).hasFDerivAt.const_add c
  rw [comparisonReadout_eq D T c]
  exact (hp.prodMk hf.fst).prodMk hf.snd

/-- The derivative of the comparison readout: the planar part of the state and the compact derivative. -/
theorem comparisonReadout_fderiv_apply {k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt} {k₁ : SmoothEmbedding I₁ IK ∞ N₁ Cpt}
    {u : C(Square, Tgt)} {K : CobordismFixedBoundaryAmbientFrame iK (projC u)}
    (T : CobordismFixedBoundaryCompactTube (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) iK k₀ k₁ (projC u)
      K.matrix) (c : ℂ) (z : Point) (x : Vₑ)
    (hR : DifferentiableAt ℝ (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix)) (z, projV D x)) (a : Point) (ξ : Vₑ) :
    fderiv ℝ (retainedCompactComparisonReadout D T c) (z, x) (a, ξ) =
      ((ξ.1.1, (fderiv ℝ (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix)) (z, projV D x) (a, projV D ξ)).1),
        (fderiv ℝ (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix)) (z, projV D x) (a, projV D ξ)).2) := by
  have hR' := hR.hasFDerivAt
  rw [← coordL_apply D z x] at hR'
  rw [(comparisonReadout_hasFDerivAt D T c (z, x) hR').fderiv]
  rfl

/-- **The comparison residual is the embedded compact residual.** Near the fibre over the crossing (`c + x.1.1 ∈ Z`)
and inside the compact tube radius, the unprojected ambient residual of the retained comparison readout of `A`
(edge-first inclusion, any genuine normalizer) is the compact unprojected ambient residual of the compact readout of
`Q` (compact inclusion, any genuine normalizer), with zero planar part. -/
theorem comparisonResidual_eq {k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt} {k₁ : SmoothEmbedding I₁ IK ∞ N₁ Cpt}
    {u : C(Square, Tgt)} {K : CobordismFixedBoundaryAmbientFrame iK (projC u)}
    {A : StripData σM} {Q : StripData σK} {Z : Set ℂ}
    (hSplit : ProductNearFibre D A Q Z)
    (hu : ContMDiffOn 𝓘(ℝ, Point) IE ∞ (stripMap u) closedStrip)
    (T : CobordismFixedBoundaryCompactTube (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) iK k₀ k₁ (projC u)
      K.matrix) (c : ℂ)
    (ne : Wₑ → Tgt) {Oe : Set Wₑ} (hOe : IsOpen Oe) (hne : ContMDiffOn 𝓘(ℝ, Wₑ) IE ∞ ne Oe)
    (hdome : MapsTo iM univ Oe) (hlefte : LeftInverse ne iM)
    (nc : Wₖ → Cpt) {Oc : Set Wₖ} (hOc : IsOpen Oc) (hnc : ContMDiffOn 𝓘(ℝ, Wₖ) IK ∞ nc Oc)
    (hdomc : MapsTo iK univ Oc) (hleftc : LeftInverse nc iK)
    (z : Point) (hz : z ∈ openStrip) (s w : Point) (τ : ℝ) (x : Vₑ)
    (hx : projV D x ∈ ball (0 : Vₖ) T.radius) (hxZ : c + x.1.1 ∈ Z) :
    tubeAmbientResidual (retainedCompactComparisonReadout D T c)
        (fun a ↦ spatialAmbientStructure iM ne A.complexStructure (τ, a)) z s w x =
      embedW D (tubeAmbientResidual (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix))
        (fun a ↦ spatialAmbientStructure iK nc Q.complexStructure (τ, a)) z s w (projV D x)) := by
  let Γ := retainedCompactPhysicalTube D T
  have hΓ : ContMDiffAt 𝓘(ℝ, Point × Vₖ) IK ∞ Γ (z, projV D x) :=
    retainedCompactPhysicalTube_smooth D T hu z hz (projV D x) hx
  have hΓd : MDifferentiableAt 𝓘(ℝ, Point × Vₖ) IK Γ (z, projV D x) := hΓ.mdifferentiableAt (by simp)
  have hloc : (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix)) =ᶠ[𝓝 (z, projV D x)] (⇑iK ∘ Γ) := by
    filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds hx] with p hp
    exact (retainedCompactPhysicalTube_readout D T p.1 p.2 hp).symm
  have hiΓ : DifferentiableAt ℝ (⇑iK ∘ Γ) (z, projV D x) :=
    ((iK).contMDiff.contMDiffAt.comp _ hΓ).contDiffAt.differentiableAt (by simp)
  have hR : DifferentiableAt ℝ (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix)) (z, projV D x) := hiΓ.congr_of_eventuallyEq hloc
  have hRd (b : Point × Vₖ) : fderiv ℝ (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix)) (z, projV D x) b =
      mfderiv IK 𝓘(ℝ, Wₖ) iK (Γ (z, projV D x)) (mfderiv 𝓘(ℝ, Point × Vₖ) IK Γ (z, projV D x) b) := by
    rw [hloc.fderiv_eq (𝕜 := ℝ)]
    have hc := mfderiv_comp (z, projV D x) ((iK).contMDiff.mdifferentiableAt (by simp)) hΓd
    rw [mfderiv_eq_fderiv] at hc
    exact congrArg (fun L : (Point × Vₖ) →L[ℝ] Wₖ ↦ L b) hc
  have hRv : (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix)) (z, projV D x) = iK (Γ (z, projV D x)) := hloc.eq_of_nhds
  have hVal : retainedCompactComparisonReadout D T c (z, x) =
      iM ((c + x.1.1, (Γ (z, projV D x)).1), (Γ (z, projV D x)).2) :=
    retainedCompactComparisonReadout_embedded D T c z x hx
  have hD (b : Point) : fderiv ℝ (retainedCompactComparisonReadout D T c) (z, x) (b, 0) =
      embedW D (fderiv ℝ (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix)) (z, projV D x) (b, 0)) := by
    rw [comparisonReadout_fderiv_apply D T c z x hR b 0, map_zero, embedW_apply]
    rfl
  have hJe (y : Cpt) (ξ : TangentSpace IK y) :
      spatialAmbientStructure iM ne A.complexStructure (τ, iM ((c + x.1.1, y.1), y.2))
        (embedW D (mfderiv IK 𝓘(ℝ, Wₖ) iK y ξ)) =
      embedW D (spatialAmbientStructure iK nc Q.complexStructure (τ, iK y) (mfderiv IK 𝓘(ℝ, Wₖ) iK y ξ)) := by
    rw [← mfderiv_iM_embed D (c + x.1.1) y ξ,
      spatialAmbientStructure_apply_inclusion iM ne A.complexStructure hOe (iM).contMDiff hne hdome hlefte,
      productNearFibre_apply D hSplit τ ((c + x.1.1, y.1), y.2) hxZ,
      spatialAmbientStructure_apply_inclusion iK nc Q.complexStructure hOc (iK).contMDiff hnc hdomc hleftc]
    simp only [mul_zero, Prod.mk.eta]
    exact mfderiv_iM_embed D (c + x.1.1) y _
  simp only [tubeAmbientResidual]
  rw [hD, hD, hVal, hRv, hRd, hRd, hJe, map_add]

end Comparison

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact
