module

public import JainFirst.Unconditional.ContinuationBreakingFrames.BreakingSplice
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart

/-!
# Zero-Hamiltonian chord coordinates and the sphere part of the edge-first ambient (roadmap R5)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`),
moving constructor `selectedMoving` (agent `cbf-m`).

* For chord-flow coordinates of a ZERO-Hamiltonian endpoint datum (the moving class: every end datum
  `retainedData … ` has `H = 0`) the flow and its inverse family are the identity on `[0, 1]`
  (`zeroCoordinates_flow_eq`, `zeroCoordinates_back_eq`), so straightening does nothing
  (`zeroCoordinates_straightC_eq`, `zeroCoordinates_straight_eq`). This is a PROVED fact about the
  `Classical.choice` coordinates `movingCollarCoordinates`, not an assumption.
* Neck closeness of the preglue at the matched chord on ANY target (`eventually_negative_neck_close'`,
  `eventually_positive_neck_close'`; the lane's versions are stated on the sphere product only).
* The sphere part of the noncompact edge-first ambient `(ℂ × (S² × S²)) × (D → S²)`:
  `sphereCoords x : Bool ⊕ D → S²` (the two trace spheres and the remaining darts; the planar factor `ℂ`
  is dropped), its compactified form `sphereCoordsC`, the linear readout `sphereProj` of its raw
  coordinates from the ambient inclusion, smoothness and derivative bounds, and the neck splices
  `negative_neckSplice` / `positive_neckSplice` of the sphere part of the preglue.
-/

@[expose] public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti Topology WithLp
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Native.BlockG2 (lengthShift)
open JainFirst.Unconditional.StageGluing.Frames.Transport (rawPt uniqueDiffOn_closedStrip')

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R³" => (Fin 3 → ℝ)
local notation "S₀" => Floer.closedStrip
local notation "eL" => PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)

/-! ## Zero-Hamiltonian chord coordinates -/

section Flow

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M} {γ : C(ChordInterval, M)}

/-- **Zero Hamiltonian: the chord flow is the identity on `[0, 1]`.** -/
theorem zeroCoordinates_flow_eq (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : M) :
    C.flow t x = x := by
  let f : ℝ → M := fun r ↦ C.flow r x
  have hf : ContMDiff 𝓘(ℝ) I ∞ f :=
    C.flow_smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hzero (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : mfderiv 𝓘(ℝ) I f s = 0 := by
    have h := C.hamiltonian_flow.2.2 s (Ioo_subset_Icc_self hs) x
    rw [show (fun y ↦ P.hamiltonian (s, y)) = fun _ ↦ 0 from funext (hH s),
      SmoothTwoForm.hamiltonianVectorField_const] at h
    exact ContinuousLinearMap.ext_ring h
  have hc : Ioo (0 : ℝ) 1 ⊆ {s | f s = f (1 / 2)} := by
    intro s hs
    exact MDifferentiableOn.apply_eq_of_mfderiv_eq_zero
      (hf.mdifferentiable (by simp)).mdifferentiableOn isOpen_Ioo
      (convex_Ioo _ _).isPreconnected hzero hs (by norm_num)
  have hall := (isClosed_eq hf.continuous continuous_const).closure_subset_iff.mpr hc
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hall
  have h1 : f t = f (1 / 2) := hall ht
  have h0 : f 0 = f (1 / 2) := hall (show (0 : ℝ) ∈ Icc 0 1 by simp)
  have hx : f 0 = x := C.flow_zero x
  change f t = x
  rw [h1, ← h0, hx]

/-- Zero Hamiltonian: the inverse family is the identity on `[0, 1]`. -/
theorem zeroCoordinates_back_eq (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : M) :
    C.back t x = x := by
  have h := C.flow_back t x
  rwa [zeroCoordinates_flow_eq C hH ht] at h

/-- Zero Hamiltonian: straightening a compactified map does nothing. -/
theorem zeroCoordinates_straightC_eq (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (m : C(Square, M)) : C.straightC m = m := by
  ext p
  exact zeroCoordinates_back_eq C hH p.2.property (m p)

/-- Zero Hamiltonian: the straightened strip map is the strip map on the closed strip. -/
theorem zeroCoordinates_straight_eq (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (hH : ∀ t x, P.hamiltonian (t, x) = 0) (m : C(Square, M)) {z : Point} (hz : z ∈ S₀) :
    C.straight m z = stripMap m z :=
  zeroCoordinates_back_eq C hH hz (stripMap m z)

end Flow

/-! ## Neck closeness on any target -/

section Close

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {P : StripData form} {L₀ L₁ : Set M}
  {lower upper : ChordInterval → Set M}

/-- **Neck closeness (negative breaking, any target).** For long necks the straightened preglue is
uniformly close to the chord start on the window `|s + R/2| ≤ 1`. -/
theorem eventually_negative_neck_close' {input : C(ChordInterval, M)}
    {x y : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ S₀, |z.1 + R / 2| ≤ 1 →
      dist (stripMap (C.straightC (negativeBreakingPreglue C w u R)) z) (x.val chordStart) ≤ η := by
  let ψ := C.chart.toOpenPartialHomeomorph
  have h0 : (0 : V) ∈ ψ.target := by
    rw [← C.center_zero]
    exact ψ.map_source C.center_mem
  have hsymm0 : ψ.symm 0 = x.val chordStart := by
    rw [← C.center_zero]
    exact ψ.left_inv C.center_mem
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (ψ.continuousAt_symm h0) η hη
  obtain ⟨R₀, hR₀⟩ := exists_negativeBreakingPreglueAt C w u hcol
  filter_upwards [eventually_ge_atTop R₀, eventually_negativeWindow_small C w u (half_pos hδ)]
    with R hR hW
  intro z hz hz1
  have hA := hR₀.at_length R hR
  obtain ⟨hus, hun, hws, hwn⟩ := hW z hz hz1
  rw [C.stripMap_straightC _ hz]
  obtain ⟨v, hv, hveq⟩ : ∃ v : V, ‖v‖ < δ ∧
      C.straight (negativeBreakingPreglue C w u R) z = ψ.symm v := by
    by_cases hl : z.1 + R / 2 ≤ -1
    · have hb := hA.beyond z hz (by linarith)
      refine ⟨ψ (C.straight u.map (z + (R, 0))), lt_trans hun (half_lt_self hδ), ?_⟩
      rw [ψ.left_inv hus]
      change C.back z.2 _ = C.back (z + (R, 0)).2 _
      rw [hb]
      simp
    by_cases hr : 1 ≤ z.1 + R / 2
    · have hc := hA.central z hz (by linarith)
      refine ⟨ψ (C.straight w.map z), lt_trans hwn (half_lt_self hδ), ?_⟩
      rw [ψ.left_inv hws]
      change C.back z.2 _ = C.back z.2 _
      rw [hc]
    have hwin : |z.1 + R / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨TauCeti.Floer.pregluingCutoff (z.1 + R / 2) • C.chart (C.straight u.map (z + (R, 0))) +
        TauCeti.Floer.pregluingCutoff (-(z.1 + R / 2)) • C.chart (C.straight w.map z), ?_, ?_⟩
    · have h := norm_cutoff_combination_lt hun hwn (z.1 + R / 2)
      linarith
    · change C.back z.2 (stripMap (negativeBreakingPreglue C w u R) z) = _
      rw [hA.formula z hz]
      unfold ChordFlowCoordinates.negativeFormula
      rw [C.back_flow, C.negativeSplice_window w.map u.map hwin]
  rw [hveq, ← hsymm0]
  exact (hcont (by rwa [dist_zero_right])).le

/-- **Neck closeness (positive breaking, any target).** For long necks the straightened preglue is
uniformly close to the chord start on the window `|s - R/2| ≤ 1`. -/
theorem eventually_positive_neck_close' {output : C(ChordInterval, M)}
    {x y : HamiltonianChord P L₀ L₁} (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ R : ℝ in atTop, ∀ z ∈ S₀, |z.1 - R / 2| ≤ 1 →
      dist (stripMap (C.straightC (positiveBreakingPreglue C w u R)) z) (x.val chordStart) ≤ η := by
  let ψ := C.chart.toOpenPartialHomeomorph
  have h0 : (0 : V) ∈ ψ.target := by
    rw [← C.center_zero]
    exact ψ.map_source C.center_mem
  have hsymm0 : ψ.symm 0 = x.val chordStart := by
    rw [← C.center_zero]
    exact ψ.left_inv C.center_mem
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (ψ.continuousAt_symm h0) η hη
  obtain ⟨R₀, hR₀⟩ := exists_positiveBreakingPreglueAt C w u hcol
  filter_upwards [eventually_ge_atTop R₀, eventually_positiveWindow_small C w u (half_pos hδ)]
    with R hR hW
  intro z hz hz1
  have hA := hR₀.at_length R hR
  obtain ⟨hws, hwn, hus, hun⟩ := hW z hz hz1
  rw [C.stripMap_straightC _ hz]
  obtain ⟨v, hv, hveq⟩ : ∃ v : V, ‖v‖ < δ ∧
      C.straight (positiveBreakingPreglue C w u R) z = ψ.symm v := by
    by_cases hl : z.1 - R / 2 ≤ -1
    · have hc := hA.central z hz (by linarith)
      refine ⟨ψ (C.straight w.map z), lt_trans hwn (half_lt_self hδ), ?_⟩
      rw [ψ.left_inv hws]
      change C.back z.2 _ = C.back z.2 _
      rw [hc]
    by_cases hr : 1 ≤ z.1 - R / 2
    · have hb := hA.beyond z hz (by linarith)
      refine ⟨ψ (C.straight u.map (z - (R, 0))), lt_trans hun (half_lt_self hδ), ?_⟩
      rw [ψ.left_inv hus]
      change C.back z.2 _ = C.back (z - (R, 0)).2 _
      rw [hb]
      simp
    have hwin : |z.1 - R / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    refine ⟨TauCeti.Floer.pregluingCutoff (z.1 - R / 2) • C.chart (C.straight w.map z) +
        TauCeti.Floer.pregluingCutoff (-(z.1 - R / 2)) • C.chart (C.straight u.map (z - (R, 0))),
      ?_, ?_⟩
    · have h := norm_cutoff_combination_lt hwn hun (z.1 - R / 2)
      linarith
    · change C.back z.2 (stripMap (positiveBreakingPreglue C w u R) z) = _
      rw [hA.formula z hz]
      unfold ChordFlowCoordinates.positiveFormula
      rw [C.back_flow, C.positiveSplice_window w.map u.map hwin]
  rw [hveq, ← hsymm0]
  exact (hcont (by rwa [dist_zero_right])).le

end Close

/-! ## The sphere part of the edge-first ambient -/

section Sphere

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))

/-- The sphere coordinates of a point of the edge-first ambient: the two trace spheres
(`inl false`, `inl true`) and the remaining darts (`inr d`). The planar factor is dropped. -/
def sphereCoords (x : Target) : Bool ⊕ D → UnitSphere
  | .inl false => x.1.2.1
  | .inl true => x.1.2.2
  | .inr d => x.2 d

theorem continuous_sphereCoords : Continuous (sphereCoords (D := D)) := by
  refine continuous_pi fun i ↦ ?_
  rcases i with b | d
  · cases b
    · exact continuous_fst.comp (continuous_snd.comp continuous_fst)
    · exact continuous_snd.comp (continuous_snd.comp continuous_fst)
  · exact (continuous_apply d).comp continuous_snd

/-- The sphere part of a compactified map into the edge-first ambient. -/
def sphereCoordsC (m : C(Square, Target)) : C(Square, Bool ⊕ D → UnitSphere) :=
  ⟨fun q ↦ sphereCoords (m q), continuous_sphereCoords.comp m.continuous⟩

theorem sphereCoordsC_apply (m : C(Square, Target)) (q : Square) :
    sphereCoordsC m q = sphereCoords (m q) := rfl

/-- The ambient inclusion of the sphere inclusion is the coercion. -/
theorem sphereInclusion_apply' (x : UnitSphere) :
    cobordismFixedBoundary_sphereInclusion x = (x : Vec3) := by
  simp only [cobordismFixedBoundary_sphereInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]

/-- The full ambient inclusion, factor by factor. -/
theorem fullIncl_apply (x : Target) :
    incl x = ((x.1.1, ((x.1.2.1 : Vec3), (x.1.2.2 : Vec3))),
      cobordismFixedBoundary_sphereProductInclusion D x.2) := by
  simp only [cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_prodAmbient_apply,
    SmoothEmbedding.coe_id, id_eq, sphereInclusion_apply']

/-- The linear readout of the raw coordinates of one sphere factor from the ambient inclusion. -/
def sphereProj : Bool ⊕ D → (Amb →L[ℝ] R³)
  | .inl false => (eL).toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ Vec3 Vec3).comp
      ((ContinuousLinearMap.snd ℝ ℂ (Vec3 × Vec3)).comp
        (ContinuousLinearMap.fst ℝ (ℂ × (Vec3 × Vec3)) (D → Vec3))))
  | .inl true => (eL).toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ Vec3 Vec3).comp
      ((ContinuousLinearMap.snd ℝ ℂ (Vec3 × Vec3)).comp
        (ContinuousLinearMap.fst ℝ (ℂ × (Vec3 × Vec3)) (D → Vec3))))
  | .inr d => (rawProj d).comp (ContinuousLinearMap.snd ℝ (ℂ × (Vec3 × Vec3)) (D → Vec3))

theorem sphereProj_incl (x : Target) (i : Bool ⊕ D) :
    sphereProj i (incl x) = rawPt (sphereCoords x i) := by
  rw [fullIncl_apply]
  rcases i with b | d
  · cases b <;> rfl
  · change rawProj d (cobordismFixedBoundary_sphereProductInclusion D x.2) = rawPt (x.2 d)
    exact rawProj_sphereIncl x.2 d

/-- One bound for the norms of all sphere readouts. -/
def sphereProjBound (D : Type) [Fintype D] : ℝ := ∑ i : Bool ⊕ D, ‖sphereProj (D := D) i‖

theorem norm_sphereProj_le (i : Bool ⊕ D) : ‖sphereProj i‖ ≤ sphereProjBound D :=
  Finset.single_le_sum (f := fun i ↦ ‖sphereProj (D := D) i‖) (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ i)

theorem sphereProjBound_nonneg (D : Type) [Fintype D] : 0 ≤ sphereProjBound D :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

/-- The sphere coordinates of a smooth map are smooth. -/
theorem sphereCoordsC_coordinate_smooth (m : C(Square, Target))
    (hm : ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap m) S₀) (i : Bool ⊕ D) :
    ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap (stripSphereCoordinate (sphereCoordsC m) i)) S₀ := by
  rw [show stripMap (stripSphereCoordinate (sphereCoordsC m) i) =
      fun z ↦ sphereCoords (stripMap m z) i from
    funext fun z ↦ stripSphereCoordinate_apply_eq _ _ _]
  rcases i with b | d
  · cases b
    · exact fun z hz ↦ (hm z hz).fst.snd.fst
    · exact fun z hz ↦ (hm z hz).fst.snd.snd
  · exact fun z hz ↦ ((contMDiff_apply (i := d) : ContMDiff (sphereProductModel D) (𝓡 2) ∞
      (fun y : D → UnitSphere ↦ y d)) _).comp_contMDiffWithinAt z (hm z hz).snd

/-- The raw sphere coordinates of a map, read linearly from its ambient inclusion. -/
theorem raw_sphereCoordsC_eq (m : C(Square, Target)) (i : Bool ⊕ D) (z : Point) :
    rawPt (stripMap (stripSphereCoordinate (sphereCoordsC m) i) z) =
      sphereProj i (incl (stripMap m z)) := by
  rw [sphereProj_incl]
  exact congrArg rawPt (stripSphereCoordinate_apply_eq _ _ _)

/-- The raw sphere coordinates of a smooth map are smooth. -/
theorem raw_sphereCoordsC_smooth (m : C(Square, Target))
    (hm : ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap m) S₀) (i : Bool ⊕ D) :
    ContDiffOn ℝ ∞ (fun z ↦ rawPt (stripMap (stripSphereCoordinate (sphereCoordsC m) i) z)) S₀ := by
  have h : ContDiffOn ℝ ∞ (fun z ↦ incl (stripMap m z)) S₀ :=
    ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.comp_contMDiffOn hm).contDiffOn
  exact ((sphereProj i).contDiff.comp_contDiffOn h).congr fun z _ ↦ raw_sphereCoordsC_eq m i z

/-- The raw derivative of one sphere coordinate is bounded by the ambient derivative. -/
theorem norm_fderivWithin_raw_sphereCoordsC_le (m : C(Square, Target))
    (hm : ContMDiffOn 𝓘(ℝ, Point) IM ∞ (stripMap m) S₀) (i : Bool ⊕ D) {z : Point} (hz : z ∈ S₀) :
    ‖fderivWithin ℝ (fun z ↦ rawPt (stripMap (stripSphereCoordinate (sphereCoordsC m) i) z)) S₀ z‖ ≤
      ‖sphereProj i‖ * ‖fderivWithin ℝ (fun z ↦ incl (stripMap m z)) S₀ z‖ := by
  have h : ContDiffOn ℝ ∞ (fun z ↦ incl (stripMap m z)) S₀ :=
    ((cobordismFixedBoundary_fullAmbientInclusion D).contMDiff.comp_contMDiffOn hm).contDiffOn
  have hd := (sphereProj i).hasFDerivAt.comp_hasFDerivWithinAt z
    ((h.differentiableOn (by simp) z hz).hasFDerivWithinAt)
  have heq : (fun z ↦ rawPt (stripMap (stripSphereCoordinate (sphereCoordsC m) i) z)) =
      fun z ↦ sphereProj i (incl (stripMap m z)) := funext fun z ↦ raw_sphereCoordsC_eq m i z
  rw [heq]
  change ‖fderivWithin ℝ (⇑(sphereProj i) ∘ fun z ↦ incl (stripMap m z)) S₀ z‖ ≤ _
  rw [hd.fderivWithin (uniqueDiffOn_closedStrip' z hz)]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Strip-map form of the raw sphere coordinates. -/
theorem raw_stripMap_sphereCoordsC (m : C(Square, Target)) (i : Bool ⊕ D) (z : Point) :
    rawPt (stripMap (sphereCoordsC m) z i) =
      rawPt (stripMap (stripSphereCoordinate (sphereCoordsC m) i) z) :=
  congrArg rawPt (stripSphereCoordinate_apply_eq _ _ _).symm

end Sphere

/-! ## The neck splices of the sphere part of the preglue -/

section Splices

variable {D : Type} [Fintype D]

variable {form : SmoothTwoForm (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
    (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {K : ContinuationData form} {P : StripData form}
  {L₀ L₁ : Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {lower upper : ChordInterval → Set (CobordismFixedBoundaryAmbient (D → UnitSphere))}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)

/-- **The sphere part of a negative preglue is a neck splice** of the sphere parts of the two pieces
(left piece `u`, right piece `w`, recentring `-(R/2)`). -/
theorem negative_neckSplice {input : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y) {R : ℝ}
    (hA : NegativeBreakingPreglueAtLength C w u R) :
    NeckSplice (sphereCoordsC (negativeBreakingPreglue C w u R)) (sphereCoordsC u.map)
      (sphereCoordsC w.map) R (-(R / 2)) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun i ↦ ?_⟩
  · change sphereCoords (negativeBreakingPreglue C w u R q) =
      sphereCoords (u.map (lengthShift (R / 2 - -(R / 2)) q.1, q.2))
    rw [hA.beyond_compact q hq, compactStripShift_apply, show R / 2 - -(R / 2) = R by ring]
  · change sphereCoords (negativeBreakingPreglue C w u R q) =
      sphereCoords (w.map (lengthShift (-(R / 2) - -(R / 2)) q.1, q.2))
    rw [hA.central_compact q hq, sub_self, lengthShift_zero]
  · exact (raw_sphereCoordsC_smooth _ hA.smooth i).congr fun z _ ↦
      raw_stripMap_sphereCoordsC _ i z

/-- **The sphere part of a positive preglue is a neck splice** of the sphere parts of the two pieces
(left piece `w`, right piece `u`, recentring `R/2`). -/
theorem positive_neckSplice {output : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    (C : ChordFlowCoordinates P L₀ L₁ x.val V)
    (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x) {R : ℝ}
    (hA : PositiveBreakingPreglueAtLength C w u R) :
    NeckSplice (sphereCoordsC (positiveBreakingPreglue C w u R)) (sphereCoordsC w.map)
      (sphereCoordsC u.map) R (R / 2) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, fun i ↦ ?_⟩
  · change sphereCoords (positiveBreakingPreglue C w u R q) =
      sphereCoords (w.map (lengthShift (R / 2 - R / 2) q.1, q.2))
    rw [hA.central_compact q hq, sub_self, lengthShift_zero]
  · change sphereCoords (positiveBreakingPreglue C w u R q) =
      sphereCoords (u.map (lengthShift (-(R / 2) - R / 2) q.1, q.2))
    rw [hA.beyond_compact q hq, compactStripShift_apply, show -(R / 2) - R / 2 = -R by ring]
  · exact (raw_sphereCoordsC_smooth _ hA.smooth i).congr fun z _ ↦
      raw_stripMap_sphereCoordsC _ i z

end Splices

end JainFirst.Unconditional.ContinuationBreakingFrames
