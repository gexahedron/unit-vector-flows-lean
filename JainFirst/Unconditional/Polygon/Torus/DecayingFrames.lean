module

public import JainFirst.Unconditional.Polygon.Torus.TubeSymbol
public import JainFirst.Unconditional.Polygon.Torus.DartFamiliesTC
public import JainFirst.Unconditional.Polygon.Torus.FrameRealization
public import JainFirst.Floer.V4.PairExistence.StripLongitudinalTangents
public import JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
public import JainFirst.Unconditional.Polygon.Spec.PairRegularity
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.GraphCompatibleAxisSpan
import all JainFirst.Floer.V4.PairExistence.GraphAxisRotation

/-!
# The dart frames of a height-pair strip (gate2-torus2, package G5, decaying frames)

For a strip `u` of a height pair, a rotation transport `T` and a dart `d` the *dart frame* is

* `sFrame d z = R(z)(ι_d ∂ₛua_d)`,  `tFrame d z = R(z)(ι_d (∂ₜua_d − X_d ua_d))`,

`R(z)` the Gram read of the literal tube, derivatives within the closed strip. Both are smooth on the
closed strip (`contDiffOn_sFrame`), the literal symbol annihilates their jets (`tubeSymbol_sFrame`,
`tubeSymbol_tFrame`; from the dart families of G4 and the frame symbol of G2), and the literal
principal coefficient maps `sFrame ↦ tFrame ↦ −sFrame` (`principal_sFrame`, `principal_tFrame`; from
the block form, `Jᵃ² = −1` and the ambient equation). For a torus pair the boundary values of
`sFrame` are in the curved planes (`sFrame_mem_planes`, through the trace clauses of the realized
chart and the dartwise compatible axes of the torus brane). Hence
**`frameRealized_dartFrame`**: `(sFrame d, tFrame d)` is a realized frame (real lines at both edges)
of the literal spatial linearization of every spatial chart datum.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon.Torus

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Point" => (ℝ × ℝ)

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Ambient" => (D → Vec3)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "P" => (D → UnitSphere)
local notation "Iₐ" => 𝓘(ℝ, Ambient)
local notation "Jets" => RoundGraphSpatialJetFeatures E

private theorem uniqueDiffOn_closedStrip' : UniqueDiffOn ℝ (closedStrip : Set Point) := by
  have heq : (closedStrip : Set Point) = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp only [closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [heq]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

private theorem closedStrip_mem_nhds₅ {z : Point} (hz : z ∈ openStrip) : closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

private theorem openStrip_isOpen₅ : IsOpen (openStrip : Set Point) :=
  isOpen_Ioo.preimage continuous_snd

/-! ### Ambient facts along a strip -/

/-- The `d`-th projection of an inclusion derivative is the inclusion derivative of the `d`-th
model component. -/
theorem dartProj_inclusion (d : D) (y : P) (v : TangentSpace Iₛ y) [DecidableEq D] :
    dartProj d (mfderiv Iₛ Iₐ (sphereProductInclusion D) y v) =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) y (Pi.single d (v d) : Fibre) := by
  funext e
  rw [sphereProductInclusion_mfderiv_apply]
  by_cases he : e = d
  · subst he
    rw [dartProj_self, sphereProductInclusion_mfderiv_apply, Pi.single_eq_same]
  · rw [dartProj_ne he, Pi.single_eq_of_ne he, map_zero]

/-- The ambient structure commutes with the dart projections. -/
theorem heightJ_dartProj (X Y : Option V2.Label) {y : Ambient}
    (hy : y ∈ sphereProductAmbientOpen D) (d : D) (A : Ambient) :
    heightJ G φ X Y y (dartProj d A) = dartProj d (heightJ G φ X Y y A) := by
  classical
  funext e
  unfold heightJ
  by_cases he : e = d
  · subst he
    rw [dartProj_self, roundSpatialAmbientStructure_height_component G φ X Y 0 hy hy e rfl,
      dartProj_self, ← roundSpatialAmbientStructure_height_component G φ X Y 0 hy hy e rfl]
  · rw [dartProj_ne he, roundSpatialAmbientStructure_height_component G φ X Y 0 hy hy e rfl,
      dartProj_ne he, Pi.single_zero, map_zero, Pi.zero_apply]

theorem heightJ_inclusion_sq (X Y : Option V2.Label) (x : P) (v : TangentSpace Iₛ x) :
    heightJ G φ X Y (sphereProductInclusion D x)
        (heightJ G φ X Y (sphereProductInclusion D x)
          (mfderiv Iₛ Iₐ (sphereProductInclusion D) x v)) =
      -mfderiv Iₛ Iₐ (sphereProductInclusion D) x v :=
  roundSpatialAmbientStructure_height_sq G φ X Y 0 x v

variable {X Y : Option V2.Label}
  {input output : HamiltonianChord (roundGraphHeightPairData G φ X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (u : Strip (roundGraphHeightPairData G φ X Y) input output)

/-- The within-strip ambient derivative is the inclusion derivative of the within-strip manifold
derivative. -/
theorem fderivWithin_stripAmbient {w : Point} (hw : w ∈ closedStrip) (a : Point) :
    fderivWithin ℝ (stripAmbient u.map) closedStrip w a =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map w)
        (mfderivWithin 𝓘(ℝ, Point) Iₛ (stripMap u.map) closedStrip w a) := by
  have hu : MDifferentiableWithinAt 𝓘(ℝ, Point) Iₛ (stripMap u.map) closedStrip w :=
    (u.smooth w hw).mdifferentiableWithinAt (by simp)
  have hi : MDifferentiableAt Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map w) :=
    (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, Point) closedStrip w :=
    (uniqueDiffOn_closedStrip' w hw).uniqueMDiffWithinAt
  have h := mfderiv_comp_mfderivWithin w hi hu hU
  rw [mfderivWithin_eq_fderivWithin] at h
  exact DFunLike.congr_fun h a

/-- The ambient perturbed time derivative is the inclusion derivative of a tangent vector. -/
theorem fderivWithin_stripAmbient_time {w : Point} (hw : w ∈ closedStrip) :
    fderivWithin ℝ (stripAmbient u.map) closedStrip w (0, 1) -
        heightX G φ X Y (stripAmbient u.map w) =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map w)
        (mfderivWithin 𝓘(ℝ, Point) Iₛ (stripMap u.map) closedStrip w (0, 1) -
          (sphereProductForm D).hamiltonianVectorField
            (sphereProductHeight (roundGraphHeightAxes G φ X Y)) (stripMap u.map w)) := by
  rw [fderivWithin_stripAmbient G φ u hw, heightX, stripAmbient, spatialAmbientHeightField_eq,
    ContinuousLinearMap.map_sub]

/-- Consequences of the ambient equation at a point of the open strip. -/
theorem heightJ_stripAmbient_s {z : Point} (hz : z ∈ openStrip) :
    heightJ G φ X Y (stripAmbient u.map z) (fderiv ℝ (stripAmbient u.map) z (1, 0)) =
      fderiv ℝ (stripAmbient u.map) z (0, 1) - heightX G φ X Y (stripAmbient u.map z) := by
  have h := heightAmbientResidual_eq_zero G φ X Y u hz
  unfold ambientResidual at h
  have hs : fderiv ℝ (stripAmbient u.map) z (1, 0) =
      -heightJ G φ X Y (stripAmbient u.map z)
        (fderiv ℝ (stripAmbient u.map) z (0, 1) - heightX G φ X Y (stripAmbient u.map z)) :=
    eq_neg_of_add_eq_zero_left h
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have ht := fderivWithin_stripAmbient_time G φ u hzC
  rw [fderivWithin_of_mem_nhds (closedStrip_mem_nhds₅ hz)] at ht
  rw [hs, map_neg, ht]
  change -heightJ G φ X Y (sphereProductInclusion D (stripMap u.map z))
    (heightJ G φ X Y (sphereProductInclusion D (stripMap u.map z)) _) = _
  rw [heightJ_inclusion_sq, neg_neg]

theorem heightJ_stripAmbient_t {z : Point} (hz : z ∈ openStrip) :
    heightJ G φ X Y (stripAmbient u.map z)
        (fderiv ℝ (stripAmbient u.map) z (0, 1) - heightX G φ X Y (stripAmbient u.map z)) =
      -fderiv ℝ (stripAmbient u.map) z (1, 0) := by
  have h := heightAmbientResidual_eq_zero G φ X Y u hz
  unfold ambientResidual at h
  exact (neg_eq_of_add_eq_zero_right h).symm

/-! ### The dart frames -/

variable (T : StripProductTransport
    (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))

/-- The longitudinal dart frame field. -/
@[expose] def sFrame (d : D) (z : Point) : Fibre :=
  tubeRead G φ u T z (dartProj d (fderivWithin ℝ (stripAmbient u.map) closedStrip z (1, 0)))

/-- The transverse dart frame field. -/
@[expose] def tFrame (d : D) (z : Point) : Fibre :=
  tubeRead G φ u T z (dartProj d (fderivWithin ℝ (stripAmbient u.map) closedStrip z (0, 1) -
    heightX G φ X Y (stripAmbient u.map z)))

theorem contDiffOn_tubeRead_apply {W : Point → Ambient} (hW : ContDiffOn ℝ ∞ W closedStrip) :
    ContDiffOn ℝ ∞ (fun z ↦ tubeRead G φ u T z (W z)) closedStrip := by
  have hdom := isOpen_roundGraphSpatialCoefficientDomain G φ (HeightGraphStripMap.ofStrip G X Y u)
  have hR := contDiffOn_roundGraphSpatialRead G φ (HeightGraphStripMap.ofStrip G X Y u)
  have hχ : ContDiffOn ℝ ∞ (fun z ↦ (roundGraphSpatialFeatureMap G φ
      (HeightGraphStripMap.ofStrip G X Y u) T z, (0 : Fibre))) closedStrip :=
    (contDiffOn_roundGraphSpatialFeatureMap G φ _ T).prodMk contDiffOn_const
  have hc := hR.comp hχ (fun z _ ↦ tube_center_mem G φ u T z)
  exact hc.clm_apply hW

theorem contDiffOn_sFrame (d : D) : ContDiffOn ℝ ∞ (sFrame G φ u T d) closedStrip := by
  have h1 := (contDiffOn_stripAmbient G φ u).fderivWithin uniqueDiffOn_closedStrip' (m := ∞)
    (by simp)
  exact contDiffOn_tubeRead_apply G φ u T ((dartProj d).contDiff.comp_contDiffOn
    (h1.clm_apply contDiffOn_const))

theorem contDiffOn_tFrame (d : D) : ContDiffOn ℝ ∞ (tFrame G φ u T d) closedStrip := by
  have h1 := (contDiffOn_stripAmbient G φ u).fderivWithin uniqueDiffOn_closedStrip' (m := ∞)
    (by simp)
  have h2 : ContDiffOn ℝ ∞ (fun z ↦ heightX G φ X Y (stripAmbient u.map z)) closedStrip :=
    (heightX G φ X Y).contDiff.comp_contDiffOn (contDiffOn_stripAmbient G φ u)
  exact contDiffOn_tubeRead_apply G φ u T ((dartProj d).contDiff.comp_contDiffOn
    ((h1.clm_apply contDiffOn_const).sub h2))

/-- The literal principal coefficient at the centre. -/
theorem principal_apply (z : Point) (x : Fibre) :
    roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
        (roundGraphHeightPairData G φ X Y).complexStructure (roundGraphSpatialJetAt G φ
          (HeightGraphStripMap.ofStrip G X Y u) T z, 0) x =
      tubeRead G φ u T z (heightJ G φ X Y (stripAmbient u.map z) (tubeVertical G φ u T z x)) := by
  unfold roundGraphSpatialPrincipal roundGraphSpatialPrimary roundGraphSpatialComplex
    roundGraphSpatialJetAt
  dsimp only
  rw [heightJ_eq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  have h0 := tube_zero G φ u T z
  rw [h0]
  rfl

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}

/-- Inclusion tangents are read back by the vertical derivative. -/
theorem tubeVertical_tubeRead_strip (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) {w : Point} (hw : w ∈ closedStrip)
    (x : TangentSpace Iₛ (stripMap u.map w)) :
    tubeVertical G φ u T w (tubeRead G φ u T w
        (mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map w) x)) =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map w) x := by
  have h := tubeVertical_tubeRead_inclusion G φ u T S hTube hw
  rw [hMap] at h
  exact h x

/-- The longitudinal dart field is an inclusion tangent. -/
theorem sField_eq_inclusion (d : D) {w : Point} (hw : w ∈ closedStrip) [DecidableEq D] :
    dartProj d (fderivWithin ℝ (stripAmbient u.map) closedStrip w (1, 0)) =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map w)
        (Pi.single d ((mfderivWithin 𝓘(ℝ, Point) Iₛ (stripMap u.map) closedStrip w (1, 0) :
          Fibre) d) : Fibre) := by
  rw [fderivWithin_stripAmbient G φ u hw, dartProj_inclusion]

/-- The transverse dart field is an inclusion tangent. -/
theorem tField_eq_inclusion (d : D) {w : Point} (hw : w ∈ closedStrip) [DecidableEq D] :
    dartProj d (fderivWithin ℝ (stripAmbient u.map) closedStrip w (0, 1) -
        heightX G φ X Y (stripAmbient u.map w)) =
      mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map w)
        (Pi.single d ((mfderivWithin 𝓘(ℝ, Point) Iₛ (stripMap u.map) closedStrip w (0, 1) -
          (sphereProductForm D).hamiltonianVectorField
            (sphereProductHeight (roundGraphHeightAxes G φ X Y)) (stripMap u.map w) : Fibre) d) :
          Fibre) := by
  rw [fderivWithin_stripAmbient_time G φ u hw, dartProj_inclusion]

theorem tubeVertical_sFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) (d : D) {w : Point} (hw : w ∈ closedStrip) :
    tubeVertical G φ u T w (sFrame G φ u T d w) =
      dartProj d (fderivWithin ℝ (stripAmbient u.map) closedStrip w (1, 0)) := by
  classical
  unfold sFrame
  rw [sField_eq_inclusion G φ u d hw, tubeVertical_tubeRead_strip G φ u T S hTube hMap hw]

theorem tubeVertical_tFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) (d : D) {w : Point} (hw : w ∈ closedStrip) :
    tubeVertical G φ u T w (tFrame G φ u T d w) =
      dartProj d (fderivWithin ℝ (stripAmbient u.map) closedStrip w (0, 1) -
        heightX G φ X Y (stripAmbient u.map w)) := by
  classical
  unfold tFrame
  rw [tField_eq_inclusion G φ u d hw, tubeVertical_tubeRead_strip G φ u T S hTube hMap hw]

/-- **Kernel identity of the longitudinal frame.** -/
theorem tubeSymbol_sFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) (d : D) {z : Point} (hz : z ∈ openStrip) :
    tubeSymbol G φ u T z (sFrame G φ u T d z, fderiv ℝ (sFrame G φ u T d) z (1, 0),
      fderiv ℝ (sFrame G φ u T d) z (0, 1)) = 0 := by
  have hσ : DifferentiableAt ℝ (sFrame G φ u T d) z :=
    (((contDiffOn_sFrame G φ u T d) z (Ioo_subset_Icc_self hz)).contDiffAt
      (closedStrip_mem_nhds₅ hz)).differentiableAt (by simp)
  have hW : (fun q ↦ dartProj d (fderiv ℝ (stripAmbient u.map) q (1, 0))) =ᶠ[𝓝 z]
      fun w ↦ tubeVertical G φ u T w (sFrame G φ u T d w) := by
    filter_upwards [openStrip_isOpen₅.mem_nhds hz] with w hw
    rw [tubeVertical_sFrame G φ u T S hTube hMap d (Ioo_subset_Icc_self hw),
      fderivWithin_of_mem_nhds (closedStrip_mem_nhds₅ hw)]
  rw [tubeSymbol_frame G φ u T hz hσ hW, dartSField_linearization G φ u d hz, map_zero]

/-- **Kernel identity of the transverse frame.** -/
theorem tubeSymbol_tFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) (d : D) {z : Point} (hz : z ∈ openStrip) :
    tubeSymbol G φ u T z (tFrame G φ u T d z, fderiv ℝ (tFrame G φ u T d) z (1, 0),
      fderiv ℝ (tFrame G φ u T d) z (0, 1)) = 0 := by
  have hσ : DifferentiableAt ℝ (tFrame G φ u T d) z :=
    (((contDiffOn_tFrame G φ u T d) z (Ioo_subset_Icc_self hz)).contDiffAt
      (closedStrip_mem_nhds₅ hz)).differentiableAt (by simp)
  have hW : (fun q ↦ dartProj d (fderiv ℝ (stripAmbient u.map) q (0, 1) -
      heightX G φ X Y (stripAmbient u.map q))) =ᶠ[𝓝 z]
      fun w ↦ tubeVertical G φ u T w (tFrame G φ u T d w) := by
    filter_upwards [openStrip_isOpen₅.mem_nhds hz] with w hw
    rw [tubeVertical_tFrame G φ u T S hTube hMap d (Ioo_subset_Icc_self hw),
      fderivWithin_of_mem_nhds (closedStrip_mem_nhds₅ hw)]
  rw [tubeSymbol_frame G φ u T hz hσ hW, dartTField_linearization G φ u d hz, map_zero]

/-- **Complex structure identities of the dart frame.** -/
theorem principal_sFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) (d : D) {z : Point} (hz : z ∈ openStrip) :
    roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
        (roundGraphHeightPairData G φ X Y).complexStructure (roundGraphSpatialJetAt G φ
          (HeightGraphStripMap.ofStrip G X Y u) T z, 0) (sFrame G φ u T d z) =
      tFrame G φ u T d z := by
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hN := closedStrip_mem_nhds₅ hz
  rw [principal_apply, tubeVertical_sFrame G φ u T S hTube hMap d hzC,
    heightJ_dartProj G φ X Y (stripAmbient_mem _ _), fderivWithin_of_mem_nhds hN,
    heightJ_stripAmbient_s G φ u hz]
  unfold tFrame
  rw [fderivWithin_of_mem_nhds hN]

theorem principal_tFrame (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map) (d : D) {z : Point} (hz : z ∈ openStrip) :
    roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
        (roundGraphHeightPairData G φ X Y).complexStructure (roundGraphSpatialJetAt G φ
          (HeightGraphStripMap.ofStrip G X Y u) T z, 0) (tFrame G φ u T d z) =
      -sFrame G φ u T d z := by
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hz
  have hN := closedStrip_mem_nhds₅ hz
  rw [principal_apply, tubeVertical_tFrame G φ u T S hTube hMap d hzC,
    heightJ_dartProj G φ X Y (stripAmbient_mem _ _), fderivWithin_of_mem_nhds hN,
    heightJ_stripAmbient_t G φ u hz]
  unfold sFrame
  rw [fderivWithin_of_mem_nhds hN, map_neg, map_neg]

/-! ### Boundary values for the torus brane -/

/-- The torus brane is dartwise: the `d`-th part of a tangent vector is tangent. -/
theorem torus_tangentAt_single (y : P)
    (hy : y ∈ (NativeInterface.V2.graphBranes G φ .torus).support) (v : TangentSpace Iₛ y)
    (hv : (NativeInterface.V2.graphBranes G φ .torus).TangentAt y v) (d : D) [DecidableEq D] :
    (NativeInterface.V2.graphBranes G φ .torus).TangentAt y (Pi.single d (v d) : Fibre) := by
  obtain ⟨⟨a, ha⟩, hav⟩ := (graphTangentAt_iff_exists_compatible_axis G φ .torus y hy v).1 hv
  have ha' : (Pi.single d (a d) : D → Fin 3 → ℝ) ∈ graphCompatibleAxisModule G φ .torus := by
    change GraphAxisCompatible G φ .torus _
    intro e
    by_cases he : e = d
    · subst he
      rw [Pi.single_eq_same]
      exact ha e
    · rw [Pi.single_eq_of_ne he]
      exact ⟨rfl, rfl⟩
  refine (graphTangentAt_iff_exists_compatible_axis G φ .torus y hy _).2 ⟨⟨_, ha'⟩, ?_⟩
  funext e
  have hve := congrFun hav e
  rw [sphereProductInclusion_mfderiv_apply] at hve ⊢
  by_cases he : e = d
  · subst he
    rw [Pi.single_eq_same, ← hve]
    simp [graphAxisAmbientVelocity]
  · rw [Pi.single_eq_of_ne he, map_zero]
    simp [graphAxisAmbientVelocity, Pi.single_eq_of_ne he]

/-- The `s`-derivative of the strip along an edge is tangent to the brane of that edge. -/
theorem stripEdge_tangentAt (B : BraneData Iₛ P)
    (hEmb : IsSmoothEmbedding B.model Iₛ ∞ B.embedding) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hRange : ∀ s : ℝ, stripMap u.map (s, t) ∈ B.support) (s : ℝ) :
    B.TangentAt (stripMap u.map (s, t))
      (mfderivWithin 𝓘(ℝ, Point) Iₛ (stripMap u.map) closedStrip (s, t) (1, 0)) :=
  B.tangentAt_of_strip_longitudinal hEmb u.smooth ht hRange s

/-- The edges of a strip of a torus pair lie in the torus brane. -/
theorem stripEdge_mem_torus {Z : Option V2.Label} (hZ : V2.decoration Z = .torus) (side : Bool)
    (hside : (if side then Y else X) = Z) (s : ℝ) :
    stripMap u.map (s, if side then 1 else 0) ∈
      (NativeInterface.V2.graphBranes G φ .torus).support := by
  rw [NativeInterface.V2.graphBranes_support]
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hside ⊢
    have h := u.atLower (stripParameter s)
    subst hside
    change u.map (stripParameter s, chordParameter 0) ∈ _
    rw [show chordParameter 0 = chordStart from projIcc_of_mem zero_le_one chordStart.property]
    change _ ∈ V2.graphLabels G (V2.decoration X) at h
    rwa [hZ] at h
  · simp only [↓reduceIte] at hside ⊢
    have h := u.atUpper (stripParameter s)
    subst hside
    change u.map (stripParameter s, chordParameter 1) ∈ _
    rw [show chordParameter 1 = chordFinish from projIcc_of_mem zero_le_one chordFinish.property]
    change _ ∈ V2.graphLabels G (V2.decoration Y) at h
    rwa [hZ] at h

/-- **The longitudinal dart frame satisfies the curved boundary conditions** of a torus pair. -/
theorem sFrame_mem_planes (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus)
    (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map)
    (hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace Iₛ (stripMap (S.map 0) (s, if side then 1 else 0))),
      S.frame 0 (s, if side then 1 else 0) x ∈ planes side s ↔
        (NativeInterface.V2.graphBranes G φ (V2.decoration (if side then Y else X))).TangentAt
          (stripMap (S.map 0) (s, if side then 1 else 0)) x)
    (d : D) (side : Bool) (s : ℝ) :
    sFrame G φ u T d (s, if side then 1 else 0) ∈ planes side s := by
  classical
  have hw : ((s, if side then 1 else 0) : Point) ∈ closedStrip := by
    cases side <;> simp [closedStrip]
  let w : Point := (s, if side then 1 else 0)
  let v : Fibre := mfderivWithin 𝓘(ℝ, Point) Iₛ (stripMap u.map) closedStrip w (1, 0)
  let x : Fibre := Pi.single d (v d)
  have hpt : stripMap (S.map 0) w = stripMap u.map w := by rw [hMap]
  have key : ∀ (p p' : P) (_ : p = p') (y : Fibre),
      mfderiv Iₛ Iₐ (sphereProductInclusion D) p y = mfderiv Iₛ Iₐ (sphereProductInclusion D) p' y := by
    intro p p' h y
    subst h
    rfl
  have h1 : sFrame G φ u T d w = tubeRead G φ u T w
      (mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map w) x) := by
    unfold sFrame
    rw [sField_eq_inclusion G φ u d hw]
  have h2 : tubeRead G φ u T w (mfderiv Iₛ Iₐ (sphereProductInclusion D) (stripMap u.map w) x) =
      S.frame 0 w x := by
    rw [← key _ _ hpt]
    exact tubeRead_inclusion G φ u T S hTube hw x
  change sFrame G φ u T d w ∈ planes side s
  rw [h1, h2, hTrace]
  have hdec : V2.decoration (if side then Y else X) = .torus := by cases side <;> simp [hX, hY]
  rw [hdec]
  have keyT : ∀ (p p' : P) (_ : p = p') (y : Fibre),
      (NativeInterface.V2.graphBranes G φ .torus).TangentAt p y ↔
        (NativeInterface.V2.graphBranes G φ .torus).TangentAt p' y := by
    intro p p' h y
    subst h
    rfl
  rw [keyT _ _ hpt]
  have hValid := graphBranes_valid G φ .torus
  have hEmb := hValid.2.1.isSmoothEmbedding
  have hrange : ∀ s' : ℝ, stripMap u.map (s', if side then 1 else 0) ∈
      (NativeInterface.V2.graphBranes G φ .torus).support :=
    fun s' ↦ stripEdge_mem_torus G φ u (Z := if side then Y else X) hdec side rfl s'
  have ht : (if side then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases side <;> simp
  have hv := stripEdge_tangentAt G φ u _ hEmb ht hrange s
  exact torus_tangentAt_single G φ _ (hrange s) v hv d

/-! ### Assembly -/

/-- **The dart frame is a realized frame (real lines at both edges)** of the literal spatial
linearization of every spatial chart datum of a torus pair. -/
theorem frameRealized_dartFrame (hX : V2.decoration X = .torus) (hY : V2.decoration Y = .torus)
    (b : Point →ᵇ Jets)
    (hJet : ∀ z ∈ closedStrip,
      b z = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z)
    (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
      (roundGraphHeightPairData G φ X Y).complexStructure) (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u)
      (roundGraphHeightPairData G φ X Y).complexStructure) (U ×ˢ Metric.ball (0 : Fibre) S.radius))
    (hBg : b ∈ boundedCompositionDomain U)
    (hTube : S.compactTube =
      roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T)
    (hMap : S.map 0 = u.map)
    (hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace Iₛ (stripMap (S.map 0) (s, if side then 1 else 0))),
      S.frame 0 (s, if side then 1 else 0) x ∈ planes side s ↔
        (NativeInterface.V2.graphBranes G φ (V2.decoration (if side then Y else X))).TangentAt
          (stripMap (S.map 0) (s, if side then 1 else 0)) x)
    (d : D) :
    FrameRealized (S.spatialLinearization b U hU _ _ hG hF) scalarStripRealLine
      scalarStripRealLine (sFrame G φ u T d) (tFrame G φ u T d) := by
  have hsym (z : Point) (hz : z ∈ openStrip) (j : Fibre × Fibre × Fibre) :
      linearizationSymbol b (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
        (roundGraphHeightPairData G φ X Y).complexStructure)
        (roundGraphSpatialZerothResidual G φ (HeightGraphStripMap.ofStrip G X Y u)
          (roundGraphHeightPairData G φ X Y).complexStructure) z j = tubeSymbol G φ u T z j := by
    unfold linearizationSymbol tubeSymbol
    rw [hJet z (Ioo_subset_Icc_self hz)]
  refine frameRealized_of_symbol S b U hU _ _ hG hF hBg _ _ (contDiffOn_sFrame G φ u T d)
    (contDiffOn_tFrame G φ u T d) (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (fun z hz ↦ ?_) (fun c hc s ↦ ?_)
  · rw [hsym z hz]
    exact tubeSymbol_sFrame G φ u T S hTube hMap d hz
  · rw [hsym z hz]
    exact tubeSymbol_tFrame G φ u T S hTube hMap d hz
  · rw [hJet z (Ioo_subset_Icc_self hz)]
    exact principal_sFrame G φ u T S hTube hMap d hz
  · rw [hJet z (Ioo_subset_Icc_self hz)]
    exact principal_tFrame G φ u T S hTube hMap d hz
  · obtain ⟨-, -, hcb⟩ := hc
    have h0 := mem_scalarStripRealLine.mp (hcb s).1
    have h1 := mem_scalarStripRealLine.mp (hcb s).2
    have hp0 := sFrame_mem_planes G φ u T hX hY S hTube hMap hTrace d false s
    have hp1 := sFrame_mem_planes G φ u T hX hY S hTube hMap hTrace d true s
    simp only [Bool.false_eq_true, ↓reduceIte] at hp0 hp1
    refine ⟨?_, ?_⟩
    · simp only [frameField, h0, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ hp0
    · simp only [frameField, h1, zero_smul, add_zero]
      exact Submodule.smul_mem _ _ hp1

end JainFirst.Unconditional.Polygon.Torus
