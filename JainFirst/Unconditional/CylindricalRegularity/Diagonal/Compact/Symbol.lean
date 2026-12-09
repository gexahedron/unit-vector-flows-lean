module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.SymbolFrame
public import JainFirst.Native.StripAnalysis.ScalarStripOperator
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame

/-!
# Package S2 of the diagonal split transfer: the symbol identity (agent `ds1`)

In the certified product frame `F = id ⊕ K` of a strip `u` of a cylindrical datum `A` that is the product `i ⊕ J_Q`
near the fibre over a crossing `c` (`ProductNearFibre`), with `u` the fibre insertion of a strip `v` of the compact
datum `Q`, the centre symbol of every weighted section `C` of `A` at `u` is the planar Cauchy–Riemann symbol
`∂ₛ + i∂ₜ` direct sum the centre symbol of every weighted section `Dc` of `Q` on every compact tube of the compact
centre in the frame `K` (`centreSymbol_sameFibre_ae`).

Both symbols are computed by `centreSymbol_ae_of_strip`:

* principal parts: the structure of `A` in the frame `F` is `i ⊕ (K⁻¹ J_Q K)` (`ProductNearFibre`, the frame
  certificate `hFK`);
* zeroth-order parts: the zeroth residual of `C` is computed in the retained compact comparison readout built from the
  very tube of `Dc` (`ambientZerothResidual_hasFDerivAt_of_retainedCompactReadout`); that residual is the embedded
  compact residual (`comparisonResidual_eq`), whose derivative at the compact zero factors through the compact frame
  (`tubeAmbientResidual_derivative_fixed_by_centre_projection`, `derivative_factor_of_centre_projection`).
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

local instance symbolFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance symbolVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance symbolSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable (D : Type) [Fintype D]

local instance symbolRestManifold : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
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
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-! ## The compact zeroth coefficient -/

section CompactFactor

/-- At a point of the open strip the compact unprojected residual (compact readout, any genuine normalizer) has a
derivative at the centre that factors through the compact frame: `M = K.matrix q ∘ S`. -/
theorem exists_compactResidual_factor {k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt}
    {k₁ : SmoothEmbedding I₁ IK ∞ N₁ Cpt} {u : C(Square, Tgt)} {K : CobordismFixedBoundaryAmbientFrame iK (projC u)}
    {Q : StripData σK} (hQ : ∀ t x, Q.hamiltonian (t, x) = 0)
    {L₀ L₁ : Set Cpt} {x y : HamiltonianChord Q L₀ L₁} (v : Strip Q x y) (hv : v.map = projC u)
    (hu : ContMDiffOn 𝓘(ℝ, Point) IE ∞ (stripMap u) closedStrip)
    (T : CobordismFixedBoundaryCompactTube (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) iK k₀ k₁ (projC u)
      K.matrix)
    (nc : Wₖ → Cpt) {Oc : Set Wₖ} (hOc : IsOpen Oc) (hnc : ContMDiffOn 𝓘(ℝ, Wₖ) IK ∞ nc Oc)
    (hdomc : MapsTo iK univ Oc) (hleftc : LeftInverse nc iK)
    (z : Point) (hz : z ∈ openStrip) :
    ∃ S : Vₖ →L[ℝ] Vₖ, HasFDerivAt (tubeAmbientResidual (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix))
        (fun a ↦ spatialAmbientStructure iK nc Q.complexStructure (z.2, a)) z (1, 0) (0, 1))
      ((K.matrix (stripParameter z.1, chordParameter z.2)).comp S) 0 := by
  let Γ := retainedCompactPhysicalTube D T
  have hΓ := retainedCompactPhysicalTube_smooth D T hu z hz 0 (mem_ball_self T.radius_pos)
  have hnear : ∀ᶠ w : Vₖ in 𝓝 0, MDifferentiableAt 𝓘(ℝ, Point × Vₖ) IK Γ (z, w) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self T.radius_pos)] with w hw
    exact (retainedCompactPhysicalTube_smooth D T hu z hz w hw).mdifferentiableAt (by simp)
  have hDiff := tubeAmbientResidual_differentiableAt_of_physical_tube iK nc Q.complexStructure hOc hnc hdomc
    z (1, 0) (0, 1) z.2 hΓ
  have he (y : Point) : Γ (y, 0) = stripMap v.map y := by
    rw [hv]
    exact T.center_eq _
  have hZero := tubeAmbientResidual_zero_of_actual_strip v hQ iK nc hOc hnc hdomc hleftc z hz
    (hΓ.mdifferentiableAt (by simp)) he
  have hf := tubeAmbientResidual_derivative_fixed_by_centre_projection iK nc Q.complexStructure hOc hnc hdomc
    hleftc z (1, 0) (0, 1) z.2 hΓ hnear _ hDiff.hasFDerivAt hZero
  have hcΓ : retainedCompactPhysicalTube D T (z, 0) = projC u (stripParameter z.1, chordParameter z.2) :=
    T.center_eq _
  rw [hcΓ] at hf
  obtain ⟨S, hS⟩ := derivative_factor_of_centre_projection iK nc hOc hnc hdomc hleftc
    (projC u (stripParameter z.1, chordParameter z.2)) (K.frame (stripParameter z.1, chordParameter z.2)) _ hf
  have hMat : (mfderiv IK 𝓘(ℝ, Wₖ) iK (projC u (stripParameter z.1, chordParameter z.2))).comp
      (K.frame (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap =
        K.matrix (stripParameter z.1, chordParameter z.2) := by
    apply ContinuousLinearMap.ext
    intro w
    exact (K.matrix_eq _ w).symm
  rw [hMat] at hS
  refine ⟨S, ?_⟩
  have hloc : tubeAmbientResidual (fixedBoundaryPhysicalTube T.smoothReadout
        (cobordismFixedBoundary_physicalFeatures iK (projC u) K.matrix))
      (fun a ↦ spatialAmbientStructure iK nc Q.complexStructure (z.2, a)) z (1, 0) (0, 1) =ᶠ[𝓝 0]
      tubeAmbientResidual (⇑iK ∘ Γ)
      (fun a ↦ spatialAmbientStructure iK nc Q.complexStructure (z.2, a)) z (1, 0) (0, 1) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self T.radius_pos)] with w hw
    apply tubeAmbientResidual_congr_at
    filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds (show (z, w).2 ∈ ball (0 : Vₖ) T.radius from hw)]
      with p hp
    exact (retainedCompactPhysicalTube_readout D T p.1 p.2 hp).symm
  rw [← hS]
  exact hDiff.hasFDerivAt.congr_of_eventuallyEq hloc

end CompactFactor

/-! ## The symbol identity -/

/-- The compact principal coefficient: the compact structure read in the compact frame. -/
def compactPrincipal {u : C(Square, Tgt)} (K : CobordismFixedBoundaryAmbientFrame iK (projC u))
    (Q : StripData σK) (z : Point) : Vₖ →L[ℝ] Vₖ :=
  (K.frame (stripParameter z.1, chordParameter z.2)).symm.toContinuousLinearMap.comp
    ((Q.complexStructure.tangentEndomorphism (z.2, projC u (stripParameter z.1, chordParameter z.2))).comp
      (K.frame (stripParameter z.1, chordParameter z.2)).toContinuousLinearMap)

theorem frame_compactPrincipal {u : C(Square, Tgt)} (K : CobordismFixedBoundaryAmbientFrame iK (projC u))
    (Q : StripData σK) (z : Point) (w : Vₖ) :
    K.frame (stripParameter z.1, chordParameter z.2) (compactPrincipal D K Q z w) =
      Q.complexStructure.tangentEndomorphism (z.2, projC u (stripParameter z.1, chordParameter z.2))
        (K.frame (stripParameter z.1, chordParameter z.2) w) :=
  (K.frame _).apply_symm_apply _

/-- **Package S2 (the symbol identity).** In the certified product frame `F = id ⊕ K` of the fibre insertion `u` of
a compact strip `v` over a crossing `c` near which `A = i ⊕ J_Q`, the centre symbol of every weighted section `C` of
`A` at `u` is `(∂ₛ + i∂ₜ) ⊕` the centre symbol of every weighted section `Dc` of `Q` on every compact tube `Tc` of the
compact centre in `K`, almost everywhere on the strip. -/
theorem centreSymbol_sameFibre_ae
    {A : StripData σM} (hA : ∀ t x, A.hamiltonian (t, x) = 0)
    {Q : StripData σK} (hQ : ∀ t x, Q.hamiltonian (t, x) = 0)
    {c : ℂ} {Z : Set ℂ} (hZ : IsOpen Z) (hcZ : c ∈ Z) (hSplit : ProductNearFibre D A Q Z)
    {J₀ J₁ : Type} {E₀ E₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace J₀] [TopologicalSpace J₁]
    {I₀' : ModelWithCorners ℝ E₀ J₀} {I₁' : ModelWithCorners ℝ E₁ J₁} {M₀ M₁ : Type}
    [TopologicalSpace M₀] [ChartedSpace J₀ M₀] [TopologicalSpace M₁] [ChartedSpace J₁ M₁]
    {j₀ : SmoothEmbedding I₀' IM ∞ M₀ Tgt} {j₁ : SmoothEmbedding I₁' IM ∞ M₁ Tgt}
    {L₀ L₁ : Set Tgt} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    {L₀' L₁' : Set Cpt} {x y : HamiltonianChord Q L₀' L₁'} (v : Strip Q x y)
    (huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap c v.map)
    {k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt} {k₁ : SmoothEmbedding I₁ IK ∞ N₁ Cpt}
    (F : CobordismFixedBoundaryAmbientFrame iM u.map)
    (K : CobordismFixedBoundaryAmbientFrame iK (projC u.map))
    (hFK : ∀ q x, F.frame q x = ((x.1.1, (K.frame q (x.1.2, x.2)).1), (K.frame q (x.1.2, x.2)).2))
    (hMK : ∀ q x, F.matrix q x = ((x.1.1, (K.matrix q (x.1.2, x.2)).1), (K.matrix q (x.1.2, x.2)).2))
    (T : CobordismFixedBoundaryCompactTube iM j₀ j₁ u.map F.matrix) {δ : ℝ}
    {planes : Bool → ℝ → Submodule ℝ Vₑ} (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (Tc : CobordismFixedBoundaryCompactTube (I₀ := I₀) (I₁ := I₁) (N₀ := N₀) (N₁ := N₁) iK k₀ k₁
      (projC u.map) K.matrix) {δc : ℝ} {planesc : Bool → ℝ → Submodule ℝ Vₖ}
    (Dc : CobordismFixedBoundarySpatialSectionData Q Tc δc planesc) :
    ∀ᵐ z ∂ν, ∀ q : Vₑ × Vₑ × Vₑ,
      C.centreSymbol z q =
        ((q.2.1.1.1 + scalarStripComplexStructure q.2.2.1.1,
          (Dc.centreSymbol z ((q.1.1.2, q.1.2), (q.2.1.1.2, q.2.1.2), (q.2.2.1.2, q.2.2.2))).1),
         (Dc.centreSymbol z ((q.1.1.2, q.1.2), (q.2.1.1.2, q.2.1.2), (q.2.2.1.2, q.2.2.2))).2) := by
  have hu : ContMDiffOn 𝓘(ℝ, Point) IE ∞ (stripMap u.map) closedStrip := u.smooth
  have hv : v.map = projC u.map := by
    ext q : 1
    rw [huv]
    rfl
  have hConst : ∀ q, (u.map q).1.1 = c := by
    intro q
    rw [huv]
    rfl
  have huc : ContMDiffOn 𝓘(ℝ, Point) IK ∞ (stripMap (projC u.map)) closedStrip :=
    contMDiffOn_retainedCompactCentre D hu
  -- the compact zeroth coefficient, chosen pointwise
  have hex : ∀ z : Point, ∃ S : Vₖ →L[ℝ] Vₖ, z ∈ openStrip →
      HasFDerivAt (tubeAmbientResidual
        (fixedBoundaryPhysicalTube Tc.smoothReadout
          (cobordismFixedBoundary_physicalFeatures iK (projC u.map) K.matrix))
        (fun a ↦ spatialAmbientStructure iK Dc.normalize Q.complexStructure (z.2, a)) z (1, 0) (0, 1))
        ((K.matrix (stripParameter z.1, chordParameter z.2)).comp S) 0 := by
    intro z
    by_cases hz : z ∈ openStrip
    · obtain ⟨S, hS⟩ := exists_compactResidual_factor D hQ v hv hu Tc Dc.normalize Dc.O_open
        Dc.normalize_smooth (fun w _ ↦ Dc.ambientInclusion (mem_range_self w)) Dc.normalize_left z hz
      exact ⟨S, fun _ ↦ hS⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose S hS using hex
  -- the compact symbol
  have hDc := Dc.centreSymbol_ae_of_strip v hv hQ (compactPrincipal D K Q) S ?_ ?_
  rotate_left
  · filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    intro w
    beta_reduce
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    rw [section_timedValue Dc z hc, section_fiberDerivative Dc z hc, K.matrix_eq, K.matrix_eq,
      frame_compactPrincipal]
    exact spatialAmbientStructure_apply_inclusion iK Dc.normalize Q.complexStructure Dc.O_open
      (iK).contMDiff Dc.normalize_smooth (fun w _ ↦ Dc.ambientInclusion (mem_range_self w))
      Dc.normalize_left z.2 _ _
  · filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    beta_reduce
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    rw [section_ambientZerothResidual_eq Dc huc _ z hz, section_fiberDerivative Dc z hc]
    exact hS z hz
  -- the cylindrical symbol
  have hC := C.centreSymbol_ae_of_strip u rfl hA (fun z ↦ blockMap D scalarStripComplexStructure
    (compactPrincipal D K Q z)) (fun z ↦ blockMap D 0 (S z)) ?_ ?_
  rotate_left
  · filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    intro w
    beta_reduce
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    have hq : (u.map (stripParameter z.1, chordParameter z.2)).1.1 ∈ Z := by
      rw [hConst]
      exact hcZ
    have hP := frame_compactPrincipal D K Q z (w.1.2, w.2)
    have hframe : A.complexStructure.tangentEndomorphism (z.2, u.map (stripParameter z.1, chordParameter z.2))
        (F.frame (stripParameter z.1, chordParameter z.2) w) =
        F.frame (stripParameter z.1, chordParameter z.2)
          (blockMap D scalarStripComplexStructure (compactPrincipal D K Q z) w) := by
      rw [productNearFibre_apply D hSplit z.2 (u.map (stripParameter z.1, chordParameter z.2)) hq, hFK _ w,
        hFK _ (blockMap D _ _ w)]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · exact (AlmostComplexStructure.ofComplexModule_apply w.1.1).symm
      · exact congrArg (fun p : Vₖ ↦ p.1) hP.symm
      · exact congrArg (fun p : Vₖ ↦ p.2) hP.symm
    rw [section_timedValue C z hc, section_fiberDerivative C z hc, F.matrix_eq, F.matrix_eq, ← hframe]
    exact spatialAmbientStructure_apply_inclusion iM C.normalize A.complexStructure C.O_open
      (iM).contMDiff C.normalize_smooth (fun w _ ↦ C.ambientInclusion (mem_range_self w))
      C.normalize_left z.2 _ _
  · filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
    beta_reduce
    have hc : z ∈ closedStrip := Ioo_subset_Icc_self hz
    have hA' := C.ambientZerothResidual_hasFDerivAt_of_retainedCompactReadout D Tc c hConst hu
      (fun q x ↦ hMK q x) z hz
    -- the comparison residual is the embedded compact residual near the centre
    have hloc : tubeAmbientResidual (retainedCompactComparisonReadout D Tc c)
        (fun a ↦ spatialAmbientStructure iM C.normalize A.complexStructure (z.2, a)) z (1, 0) (0, 1) =ᶠ[𝓝 0]
        fun x ↦ embedW D (tubeAmbientResidual
          (fixedBoundaryPhysicalTube Tc.smoothReadout
            (cobordismFixedBoundary_physicalFeatures iK (projC u.map) K.matrix))
          (fun a ↦ spatialAmbientStructure iK Dc.normalize Q.complexStructure (z.2, a)) z (1, 0) (0, 1)
          (projV D x)) := by
      have h₁ : ∀ᶠ x : Vₑ in 𝓝 0, projV D x ∈ ball (0 : Vₖ) Tc.radius := by
        have hc' : ContinuousAt (fun x : Vₑ ↦ projV D x) 0 := (projV D).continuous.continuousAt
        apply hc'
        simpa only [map_zero] using isOpen_ball.mem_nhds (mem_ball_self Tc.radius_pos)
      have h₂ : ∀ᶠ x : Vₑ in 𝓝 0, c + x.1.1 ∈ Z := by
        have hc' : ContinuousAt (fun x : Vₑ ↦ c + x.1.1) 0 :=
          (continuous_const.add (continuous_fst.comp continuous_fst)).continuousAt
        apply hc'
        simpa using hZ.mem_nhds hcZ
      filter_upwards [h₁, h₂] with x hx hxZ
      exact comparisonResidual_eq D hSplit hu Tc c C.normalize C.O_open C.normalize_smooth
        (fun w _ ↦ C.ambientInclusion (mem_range_self w)) C.normalize_left Dc.normalize Dc.O_open
        Dc.normalize_smooth (fun w _ ↦ Dc.ambientInclusion (mem_range_self w)) Dc.normalize_left
        z hz (1, 0) (0, 1) z.2 x hx hxZ
    have hS0 := hS z hz
    rw [← map_zero (projV D)] at hS0
    have hcomp := (embedW D).hasFDerivAt.comp (0 : Vₑ) (hS0.comp (0 : Vₑ) (projV D).hasFDerivAt)
    have hR := hcomp.congr_of_eventuallyEq hloc
    rw [hR.fderiv] at hA'
    convert hA' using 1
    rw [section_fiberDerivative C z hc]
    apply ContinuousLinearMap.ext
    intro w
    simp only [ContinuousLinearMap.comp_apply, hMK, blockMap_apply, zero_apply,
      embedW_apply, projV_apply]
  -- combine
  filter_upwards [hC, hDc] with z hCz hDz
  intro q
  rw [hCz, hDz]
  simp only [blockMap_apply, zero_apply]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [add_assoc]

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact
