module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Interfaces
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSection
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeSectionDerivative
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame

/-!
# Package S1 of the diagonal split transfer: the compact companion section (agent `ds1`)

For a strip `u` of the cylindrical datum whose compact projection is a strip `v` of the compact datum `Q`, a frame
`F` of `u` whose matrix is the planar identity times the matrix of a compact frame `K` of the compact centre, and any
weighted section `C` of `u` (it supplies only a bounded first spatial background), we construct, at any weight
`δ ≥ 0`:

* the compact tube `Tc` of the compact centre in the frame `K`, with the literal compact branes `k₀`, `k₁`
  (`exists_cobordismFixedBoundary_compactNativeTube`);
* the weighted section `Dc` of `Q` at `v` on the trace planes of `K`
  (`exists_cobordismFixedBoundary_actualSpatialSection`), centred at the compact centre with zero value and
  derivative `Dc.linearization`.

The bound on the compact first spatial background is the image of the bound on the cylindrical one under the
constant linear projection `(t, w, M) ↦ (t, π w, π ∘ M ∘ ι)` (`π` forgets the planar factor, `ι` inserts zero).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local instance compactFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance compactVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance compactSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable (D : Type) [Fintype D]

local instance compactRestManifold : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Tgt" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Cpt" => ((UnitSphere × UnitSphere) × (D → UnitSphere))
local notation "IM" => NativeCylindricalAdmissible.Model D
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

/-! ## The bounded first spatial background of a weighted section (generic) -/

section GenericBound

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

/-- The bounded first spatial background of any weighted section bounds the derivative of the features. -/
theorem features_bound_of_section (C : CobordismFixedBoundarySpatialSectionData A T δ planes) :
    ∃ B : ℝ, ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix) closedStrip z‖ ≤ B := by
  obtain ⟨b, hb⟩ := C.background.map_bounded'
  refine ⟨‖(C.background 0).2‖ + b, fun z hz ↦ ?_⟩
  have h := C.background_exact z hz
  have hd : dist (C.background z).2 (C.background 0).2 ≤ b :=
    (le_max_right (dist (C.background z).1 (C.background 0).1)
      (dist (C.background z).2 (C.background 0).2)).trans (hb z 0)
  have hn : ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u₀ F.matrix) closedStrip z‖ =
      ‖(C.background z).2‖ := by rw [h]; rfl
  have ht := norm_le_norm_add_norm_sub' (C.background z).2 (C.background 0).2
  rw [← dist_eq_norm] at ht
  rw [hn]
  linarith

end GenericBound

/-! ## The constant projection of the first spatial background -/

/-- Forget the planar ambient coordinate. -/
def ambientProj : Wₑ →L[ℝ] Wₖ :=
  ((ContinuousLinearMap.snd ℝ ℂ (Vec3 × Vec3)).comp (ContinuousLinearMap.fst ℝ _ (D → Vec3))).prod
    (ContinuousLinearMap.snd ℝ _ (D → Vec3))

/-- Insert zero in the planar model coordinate. -/
def modelIncl : Vₖ →L[ℝ] Vₑ :=
  ((ContinuousLinearMap.inr ℝ ℂ (R² × R²)).comp (ContinuousLinearMap.fst ℝ (R² × R²) (D → R²))).prod
    (ContinuousLinearMap.snd ℝ (R² × R²) (D → R²))

/-- The compact block of an ambient matrix. -/
def matrixProj : (Vₑ →L[ℝ] Wₑ) →L[ℝ] (Vₖ →L[ℝ] Wₖ) :=
  ((ContinuousLinearMap.compL ℝ Vₖ Vₑ Wₖ).flip (modelIncl D)).comp
    (ContinuousLinearMap.compL ℝ Vₑ Wₑ Wₖ (ambientProj D))

/-- The projection of the features `(time, point, matrix)`. -/
def featureProj : CobordismFixedBoundaryFeatures Vₑ Wₑ →L[ℝ] CobordismFixedBoundaryFeatures Vₖ Wₖ :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap ((ambientProj D).prodMap (matrixProj D))

theorem matrixProj_apply (M : Vₑ →L[ℝ] Wₑ) (y : Vₖ) :
    matrixProj D M y = ambientProj D (M ((0, y.1), y.2)) := rfl

theorem iK_projC (u : C(Square, Tgt)) (q : Square) :
    iK (projC u q) = ambientProj D (iM (u q)) := by
  simp [cobordismFixedBoundary_compactProductInclusion, cobordismFixedBoundary_fullAmbientInclusion,
    cobordismFixedBoundary_compactCentre, ambientProj]

/-- The compact features are the constant linear projection of the cylindrical ones. -/
theorem compactFeatures_eq (u : C(Square, Tgt))
    (F : CobordismFixedBoundaryAmbientFrame iM u) (K : CobordismFixedBoundaryAmbientFrame iK (projC u))
    (hMK : ∀ q x, F.matrix q x = ((x.1.1, (K.matrix q (x.1.2, x.2)).1), (K.matrix q (x.1.2, x.2)).2)) :
    cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix =
      featureProj D ∘ cobordismFixedBoundary_physicalFeatures iM u F.matrix := by
  funext z
  let q : Square := (stripParameter z.1, chordParameter z.2)
  have hm : K.matrix q = matrixProj D (F.matrix q) := by
    apply ContinuousLinearMap.ext
    intro y
    rw [matrixProj_apply, hMK]
    rfl
  change ((chordParameter z.2).val, iK (projC u q), K.matrix q) =
    ((chordParameter z.2).val, ambientProj D (iM (u q)), matrixProj D (F.matrix q))
  rw [iK_projC, hm]

private theorem companion_uniqueDiffOn : UniqueDiffOn ℝ closedStrip := by
  have he : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := Set.ext (fun z ↦ by simp [closedStrip])
  rw [he]
  exact uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one

/-- A bound on the cylindrical first spatial background bounds the compact one. -/
theorem compactFeatures_bound (u : C(Square, Tgt))
    (hu : ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap u) closedStrip)
    (F : CobordismFixedBoundaryAmbientFrame iM u) (K : CobordismFixedBoundaryAmbientFrame iK (projC u))
    (hMK : ∀ q x, F.matrix q x = ((x.1.1, (K.matrix q (x.1.2, x.2)).1), (K.matrix q (x.1.2, x.2)).2))
    {B : ℝ} (hB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures iM u F.matrix) closedStrip z‖ ≤ B) :
    ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix) closedStrip z‖ ≤
        ‖featureProj D‖ * B := by
  intro z hz
  have hf := (contDiffOn_cobordismFixedBoundary_physicalFeatures iM u F hu).differentiableOn
    (by simp) z hz
  have hd := ((featureProj D).hasFDerivAt.comp_hasFDerivWithinAt z hf.hasFDerivWithinAt).fderivWithin
    (companion_uniqueDiffOn z hz)
  rw [compactFeatures_eq D u F K hMK, hd]
  exact ((featureProj D).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (hB z hz) (norm_nonneg _))

/-! ## Package S1 -/

variable {B₀ H₀ N₀ B₂ H₂ N₂ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ B₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂]

/-- The compact section at a compact strip `v` with `v.map = mc`, in any frame of `mc`. -/
theorem exists_compactSection_of_map
    (Q : StripData σK) (hQ : ∀ t x, Q.hamiltonian (t, x) = 0)
    (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt) (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt)
    {x y : HamiltonianChord Q (range k₀) (range k₁)} (v : Strip Q x y)
    (mc : C(Square, Cpt)) (hv : v.map = mc) (K : CobordismFixedBoundaryAmbientFrame iK mc)
    {B : ℝ} (hB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures iK mc K.matrix) closedStrip z‖ ≤ B)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ (h₀ : ∀ s, mc (s, chordStart) ∈ range k₀) (h₁ : ∀ s, mc (s, chordFinish) ∈ range k₁)
      (Tc : CobordismFixedBoundaryCompactTube iK k₀ k₁ mc K.matrix)
      (Dc : CobordismFixedBoundarySpatialSectionData Q Tc δ
        (cobordismFixedBoundaryTracePlanes k₀ k₁ mc K.frame h₀ h₁)),
      Dc.S.map 0 = mc ∧ Dc.sectionMap 0 = 0 ∧ HasFDerivAt Dc.sectionMap Dc.linearization 0 := by
  subst hv
  obtain ⟨Tc⟩ := exists_cobordismFixedBoundary_compactNativeTube iK k₀ k₁ v.map K.matrix K.frame
    K.matrix_eq v.atLower v.atUpper
  obtain ⟨Dc⟩ := exists_cobordismFixedBoundary_actualSpatialSection v hQ K Tc v.atLower v.atUpper B hB δ hδ
  refine ⟨v.atLower, v.atUpper, Tc, Dc, Dc.centre, ?_, Dc.section_hasFDerivAt_zero⟩
  simp only [CobordismFixedBoundarySpatialSectionData.sectionMap, SpatialStripTube.spatialSection_zero]

/-- **Package S1 (the compact companion).** For a strip `u` of the cylindrical datum with compact projection a strip
`v` of the zero-H compact datum `Q`, a frame `F = id ⊕ K` of `u` (matrix form) and any weighted section `C` of `u`
(it supplies the bounded first spatial background): at every weight `δ ≥ 0` there are a compact tube `Tc` of the
compact centre in `K` with the compact branes `k₀`, `k₁` and a weighted section `Dc` of `Q` on the trace planes of
`K`, centred at the compact centre with zero value and derivative `Dc.linearization`. -/
theorem exists_compactCompanion
    {J₀ J₁ : Type} {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace J₀] [TopologicalSpace J₁]
    {I₀' : ModelWithCorners ℝ E₀ J₀} {I₁' : ModelWithCorners ℝ E₁ J₁} {M₀ M₁ : Type}
    [TopologicalSpace M₀] [ChartedSpace J₀ M₀] [TopologicalSpace M₁] [ChartedSpace J₁ M₁]
    {j₀ : SmoothEmbedding I₀' IM ∞ M₀ Tgt} {j₁ : SmoothEmbedding I₁' IM ∞ M₁ Tgt}
    {A : StripData σM} {L₀ L₁ : Set Tgt} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output)
    (Q : StripData σK) (hQ : ∀ t x, Q.hamiltonian (t, x) = 0)
    (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt) (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt)
    {x y : HamiltonianChord Q (range k₀) (range k₁)} (v : Strip Q x y)
    (hv : v.map = projC u.map)
    (F : CobordismFixedBoundaryAmbientFrame iM u.map)
    (K : CobordismFixedBoundaryAmbientFrame iK (projC u.map))
    (hMK : ∀ q x, F.matrix q x = ((x.1.1, (K.matrix q (x.1.2, x.2)).1), (K.matrix q (x.1.2, x.2)).2))
    (T : CobordismFixedBoundaryCompactTube iM j₀ j₁ u.map F.matrix) {δ' : ℝ}
    {planes : Bool → ℝ → Submodule ℝ Vₑ} (C : CobordismFixedBoundarySpatialSectionData A T δ' planes)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ (h₀ : ∀ s, projC u.map (s, chordStart) ∈ range k₀) (h₁ : ∀ s, projC u.map (s, chordFinish) ∈ range k₁)
      (Tc : CobordismFixedBoundaryCompactTube iK k₀ k₁ (projC u.map) K.matrix)
      (Dc : CobordismFixedBoundarySpatialSectionData Q Tc δ
        (cobordismFixedBoundaryTracePlanes k₀ k₁ (projC u.map) K.frame h₀ h₁)),
      Dc.S.map 0 = projC u.map ∧ Dc.sectionMap 0 = 0 ∧ HasFDerivAt Dc.sectionMap Dc.linearization 0 := by
  obtain ⟨B, hB⟩ := features_bound_of_section C
  exact exists_compactSection_of_map D Q hQ k₀ k₁ v (projC u.map) hv K
    (compactFeatures_bound D u.map u.smooth F K hMK hB) δ hδ

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact
