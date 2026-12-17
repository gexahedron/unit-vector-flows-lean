module

public import JainFirst.Unconditional.ContinuationBreakingFrames.UniformTube
public import JainFirst.Unconditional.ContinuationBreakingFrames.Offset
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactChart
import all JainFirst.Floer.StripDomain
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# Framed physical sections with data fixed before the centre (roadmap R3, generic layer)

Blueprint action `continuation-maps--breaking-uniform-frames` (lane `continuation_breaking_frames`).

The published compact-chart construction
(`exists_fixedSphereProduct_nativeContinuationSection_withGeometry`) chooses its tube radius, its
readout and its coefficient domain from ONE centre. Here the same pipeline is run with every choice
made ONCE from fixed compact data, before any centre is given:

`exists_uniformFramedSections`: for a member `a₀` of an admissible continuation family on the
sphere product with two fixed embedded branes, a compact set `KF` of actual frame features, compact
sets `K₀`, `K₁` of boundary positions and two derivative bounds `Bp`, `Bf`, there is ONE
`FixedCoefficients` datum `A` (tube radius, open coefficient domain, the two coefficient maps
`principal`, `zeroth` of the member, one compact set of backgrounds) such that EVERY centre map `P`
with an ambient frame `Fr` whose features lie in `KF`, whose boundary positions lie in `K₀`, `K₁`,
whose ambient position and frame matrix have strip derivatives `≤ Bp`, `≤ Bf`, with full ends
`output`, `input`, and whose residual vanishes off a bounded window, carries a framed physical
section `FramedSectionAt … A P` (restored section, physical clause proved in Restored.lean).

No hypothesis on the centre beyond these is used: it need not solve the equation.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology WithLp
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  (exists_continuationBoundedLength_firstJetBound)
open JainFirst.Floer.V4 (fiberDerivative hasFDerivAt_fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "Λ" => HilbertParameters

/-! ## Two elementary tools -/

section Tools

/-- Unique differentiability on the closed strip. -/
theorem uniqueDiffOn_closedStrip_sections : UniqueDiffOn ℝ Floer.closedStrip := by
  have heq : Floer.closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp only [Floer.closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]
  rw [heq]
  exact uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The strip derivative of a pair of compactified maps is bounded by the larger bound. -/
theorem norm_fderivWithin_stripMap_prodMk_le (m : C(Square, X)) (n : C(Square, Y))
    (hm : ContDiffOn ℝ ∞ (stripMap m) Floer.closedStrip) (hn : ContDiffOn ℝ ∞ (stripMap n) Floer.closedStrip)
    {B C : ℝ} {z : Point} (hz : z ∈ Floer.closedStrip)
    (hB : ‖fderivWithin ℝ (stripMap m) Floer.closedStrip z‖ ≤ B)
    (hC : ‖fderivWithin ℝ (stripMap n) Floer.closedStrip z‖ ≤ C) :
    ‖fderivWithin ℝ (stripMap (m.prodMk n)) Floer.closedStrip z‖ ≤ max B C := by
  have hD : HasFDerivWithinAt (stripMap (m.prodMk n))
      ((fderivWithin ℝ (stripMap m) Floer.closedStrip z).prod (fderivWithin ℝ (stripMap n) Floer.closedStrip z))
      Floer.closedStrip z :=
    ((hm.differentiableOn (by simp) z hz).hasFDerivWithinAt).prodMk
      (hn.differentiableOn (by simp) z hz).hasFDerivWithinAt
  rw [hD.fderivWithin (uniqueDiffOn_closedStrip_sections z hz), ContinuousLinearMap.opNorm_prod,
    Prod.norm_def]
  exact max_le_max hB hC

/-- The literal first-jet background of a smooth compactified map, with EVERY value (also off the
closed strip) in `range f × closedBall 0 B`. -/
theorem exists_jetBackground_mem [FiniteDimensional ℝ X] (f : C(Square, X))
    (hf : ContDiffOn ℝ ∞ (stripMap f) Floer.closedStrip) {B : ℝ}
    (hB : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap f) Floer.closedStrip z‖ ≤ B) :
    ∃ b : Point →ᵇ (X × (Point →L[ℝ] X)),
      (∀ z, b z ∈ range f ×ˢ closedBall (0 : Point →L[ℝ] X) B) ∧
      ∀ z ∈ Floer.closedStrip, b z = (stripMap f z, fderivWithin ℝ (stripMap f) Floer.closedStrip z) := by
  let cap (z : Point) : Point := (z.1, (chordParameter z.2 : ℝ))
  have hcap : Continuous cap :=
    continuous_fst.prodMk (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  have hcapm (z : Point) : cap z ∈ Floer.closedStrip := (chordParameter z.2).property
  have hcap_eq {z : Point} (hz : z ∈ Floer.closedStrip) : cap z = z :=
    Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
  let J (z : Point) : X × (Point →L[ℝ] X) :=
    (stripMap f z, fderivWithin ℝ (stripMap f) Floer.closedStrip z)
  have hJ : ContDiffOn ℝ ∞ J Floer.closedStrip := hf.prodMk
    (hf.fderivWithin (m := ∞) uniqueDiffOn_closedStrip_sections (by simp))
  let c : C(Point, X × (Point →L[ℝ] X)) :=
    ⟨J ∘ cap, hJ.continuousOn.comp_continuous hcap hcapm⟩
  let K : Set (X × (Point →L[ℝ] X)) := range f ×ˢ closedBall (0 : Point →L[ℝ] X) B
  have hK : IsCompact K := (isCompact_range f.continuous).prod (isCompact_closedBall _ _)
  have hcK (z : Point) : c z ∈ K := by
    refine ⟨mem_range_self (stripParameter (cap z).1, chordParameter (cap z).2), ?_⟩
    change dist (c z).2 0 ≤ B
    rw [dist_zero_right]
    exact hB (cap z) (hcapm z)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  let b : Point →ᵇ (X × (Point →L[ℝ] X)) :=
    BoundedContinuousFunction.ofNormedAddCommGroup c c.continuous C (fun z ↦ hC (c z) (hcK z))
  refine ⟨b, hcK, fun z hz ↦ ?_⟩
  change J (cap z) = J z
  rw [hcap_eq hz]

end Tools

/-! ## Fibre exactness of a compact tube on the trace planes -/

section Fibres

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M} {u : C(Square, M)}

/-- **Fibre exactness of a compact native tube, lower side.** Every fibre vector of the lower trace
plane `cobordismFixedBoundaryTracePlanes … false s` in the ball of the tube radius is carried by the
compact tube at the lower boundary point `(stripParameter s, chordStart)` into the lower brane: the
ambient image of the vector is a tangent of the brane (chain rule), so `lower_exact` applies (the
intermediate step of `cobordismFixedBoundary_originalWeightedTube_sideTangents`). -/
theorem compactTube_lower_fibre (Fr : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u Fr.matrix)
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀) (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (s : ℝ) (v : E) (hp : v ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ u Fr.frame h₀ h₁ false s)
    (hv : v ∈ ball (0 : E) T.radius) :
    T.tube ((stripParameter s, chordStart), v) ∈ range j₀ := by
  simp only [cobordismFixedBoundaryTracePlanes, Bool.false_eq_true, ite_false,
    Submodule.mem_comap] at hp
  obtain ⟨a, ha⟩ := hp
  let x₀ := (h₀ (stripParameter s)).choose
  have hx₀ : j₀ x₀ = u (stripParameter s, chordStart) := (h₀ _).choose_spec
  refine T.lower_exact _ _ hv x₀ hx₀ ⟨a, ?_⟩
  let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ, W) i x
  let b : E := Fr.frame (stripParameter s, chordStart) v
  have ha' : (mfderiv I₀ I j₀ x₀ a : E) = b := ha
  calc
    _ = D (u (stripParameter s, chordStart)) b := Fr.matrix_eq _ v
    _ = D (j₀ x₀) b := congrArg (fun x : M ↦ D x b) hx₀.symm
    _ = D (j₀ x₀) (mfderiv I₀ I j₀ x₀ a) := congrArg (D (j₀ x₀)) ha'.symm
    _ = _ := (mfderiv_comp_apply x₀ (i.contMDiff.mdifferentiableAt (by simp))
      (j₀.contMDiff.mdifferentiableAt (by simp)) a).symm

/-- **Fibre exactness of a compact native tube, upper side** (as `compactTube_lower_fibre`, with
`upper_exact` at `(stripParameter s, chordFinish)`). -/
theorem compactTube_upper_fibre (Fr : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u Fr.matrix)
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀) (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (s : ℝ) (v : E) (hp : v ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ u Fr.frame h₀ h₁ true s)
    (hv : v ∈ ball (0 : E) T.radius) :
    T.tube ((stripParameter s, chordFinish), v) ∈ range j₁ := by
  simp only [cobordismFixedBoundaryTracePlanes, ite_true, Submodule.mem_comap] at hp
  obtain ⟨a, ha⟩ := hp
  let x₁ := (h₁ (stripParameter s)).choose
  have hx₁ : j₁ x₁ = u (stripParameter s, chordFinish) := (h₁ _).choose_spec
  refine T.upper_exact _ _ hv x₁ hx₁ ⟨a, ?_⟩
  let D : M → E →L[ℝ] W := fun x ↦ mfderiv I 𝓘(ℝ, W) i x
  let b : E := Fr.frame (stripParameter s, chordFinish) v
  have ha' : (mfderiv I₁ I j₁ x₁ a : E) = b := ha
  calc
    _ = D (u (stripParameter s, chordFinish)) b := Fr.matrix_eq _ v
    _ = D (j₁ x₁) b := congrArg (fun x : M ↦ D x b) hx₁.symm
    _ = D (j₁ x₁) (mfderiv I₁ I j₁ x₁ a) := congrArg (D (j₁ x₁)) ha'.symm
    _ = _ := (mfderiv_comp_apply x₁ (i.contMDiff.mdifferentiableAt (by simp))
      (j₁.contMDiff.mdifferentiableAt (by simp)) a).symm

end Fibres

/-! ## The uniform framed sections -/

section Uniform

variable {D : Type} [Fintype D]

local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Amb" => (D → Vec3)
local notation "Base" => CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2)) (D → Vec3)
local notation "Feature" => (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3))
local notation "Jet" => ((ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
  (D → Vec3)) × (Point →L[ℝ] (ℝ × CobordismFixedBoundaryFeatures (D → EuclideanSpace ℝ (Fin 2))
    (D → Vec3))))

local instance uniformSectionsDerivFinite :
    FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
local instance uniformSectionsDerivProper : ProperSpace (Point →L[ℝ] Feature) :=
  FiniteDimensional.proper ℝ (Point →L[ℝ] Feature)

set_option synthInstance.maxHeartbeats 160000 in
/-- The jet space is proper (finite-dimensional). -/
local instance uniformSectionsJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Amb) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **Uniform framed physical sections.** One `FixedCoefficients` datum and one bounded clock `ℓ`,
chosen from the fixed compact data only, carry a framed physical section about EVERY centre in the
controlled class (STRUCTURED conclusion): the features of the section at a centre `P` with ambient
frame `Fr` are literally `ℓ × (t, incl ∘ P, Fr.matrix)`; the frame part of every fixed feature is
its second component, lies in `KF`, and at the centre of every fixed feature the readout is the
position and its vertical derivative the frame matrix. -/
theorem exists_uniformFramedSections
    (j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere))
    (j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere))
    [Nonempty N₀] [Nonempty N₁]
    {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)} (hω : form.IsNondegenerate)
    {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K' : Set (D → UnitSphere)}
    (family : AdmissibleContinuationFamily D₀ Pminus Pplus O K') (a₀ : Λ) {δ : ℝ} (hδ : 0 ≤ δ)
    {KF : Set Base} (hKF : IsCompact KF)
    (hKFact : ∀ f ∈ KF, ActualFrameFeature (cobordismFixedBoundary_sphereProductInclusion D) f)
    {Λ' : ℝ} (hΛ : ∀ f ∈ KF, ‖f.2.2‖ ≤ Λ')
    {K₀ K₁ : Set Amb} (hK₀ : IsCompact K₀)
    (hK₀i : K₀ ⊆ range (cobordismFixedBoundary_sphereProductInclusion D ∘ j₀))
    (hK₁ : IsCompact K₁) (hK₁i : K₁ ⊆ range (cobordismFixedBoundary_sphereProductInclusion D ∘ j₁))
    (Bp Bf : ℝ) :
    ∃ (A : FixedCoefficients (cobordismFixedBoundary_sphereProductInclusion D) Feature)
      (ℓ : C(Square, ℝ)),
      stripMap ℓ = (fun z : Point ↦ continuationBoundedLength 1 z.1) ∧
      (∀ f, A.frameFeature f = f.2) ∧ (∀ f ∈ A.featureSet, f.2 ∈ KF) ∧
      (∀ f ∈ A.featureSet, A.readout (f, 0) = f.2.2.1 ∧
        (fderiv ℝ A.readout (f, 0)).comp (ContinuousLinearMap.inr ℝ Feature Fibre) = f.2.2.2) ∧
      ∀ (P : C(Square, D → UnitSphere))
      (_hP : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap P) Floer.closedStrip)
      (_h₀ : ∀ s, P (s, chordStart) ∈ range j₀) (_h₁ : ∀ s, P (s, chordFinish) ∈ range j₁)
      (Fr : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_sphereProductInclusion D) P),
      (∀ q, cobordismFixedBoundaryFeature (cobordismFixedBoundary_sphereProductInclusion D) P
        Fr.matrix q ∈ KF) →
      (∀ s, cobordismFixedBoundary_sphereProductInclusion D (P (s, chordStart)) ∈ K₀) →
      (∀ s, cobordismFixedBoundary_sphereProductInclusion D (P (s, chordFinish)) ∈ K₁) →
      (∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (cobordismFixedBoundary_sphereProductInclusion D ∘
        stripMap P) Floer.closedStrip z‖ ≤ Bp) →
      (∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ (stripMap Fr.matrix) Floer.closedStrip z‖ ≤ Bf) →
      ∀ (input output : C(ChordInterval, D → UnitSphere)),
      (∀ t, P (chordStart, t) = output t ∧ P (chordFinish, t) = input t) →
      ∀ a b : ℝ, (∀ z ∈ Floer.openStrip, z.1 ∉ Icc a b →
        continuationNativeResidual (family.data a₀) P z = 0) →
      ∃ W : FramedSectionAt (family.data a₀) δ (fun _ ↦ range j₀) (fun _ ↦ range j₁)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₀)
        (fun _ ↦ cobordismFixedBoundary_embeddingBrane j₁) input output A P,
        W.features = ℓ.prodMk (cobordismFixedBoundaryFeature
          (cobordismFixedBoundary_sphereProductInclusion D) P Fr.matrix) := by
  let incl := cobordismFixedBoundary_sphereProductInclusion D
  -- the uniform compact tube
  obtain ⟨rT, readout, hrT, hro, hroKF, hTube⟩ :=
    exists_uniformCompactNativeTube incl j₀ j₁ hKF hKFact hΛ hK₀ hK₀i hK₁ hK₁i
  -- the fixed bounded clock
  obtain ⟨l, hl, _, _⟩ := exists_continuationBoundedLength_compactification (R := 1) zero_le_one
  let ℓ : C(Square, ℝ) := ⟨l ∘ Prod.fst, l.continuous.comp continuous_fst⟩
  have hℓ : stripMap ℓ = fun z : Point ↦ continuationBoundedLength 1 z.1 := funext fun z ↦ hl z.1
  have ℓSmooth : ContDiffOn ℝ ∞ (stripMap ℓ) Floer.closedStrip := by
    rw [hℓ]
    exact ((contDiff_continuationBoundedLength 1).comp contDiff_fst).contDiffOn
  obtain ⟨BL, _, hBL⟩ := exists_continuationBoundedLength_firstJetBound
  let tC : C(Square, ℝ) := ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  have tSmooth : ContDiffOn ℝ ∞ (stripMap tC) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have htB (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap tC) Floer.closedStrip z‖ ≤ 1 := by
    let L := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hD : HasFDerivWithinAt (stripMap tC) L Floer.closedStrip z :=
      (L.hasFDerivAt.hasFDerivWithinAt).congr
        (fun w hw ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one hw))
        (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
    rw [hD.fderivWithin (uniqueDiffOn_closedStrip_sections z hz)]
    exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ
  let Bχ : ℝ := max BL (max 1 (max Bp Bf))
  -- readout, clock and the ambient retraction
  let q (x : Feature × Fibre) := readout (x.1.2, x.2)
  let clock (x : Feature) : Point := (x.1, x.2.1)
  have hq : ContDiff ℝ ∞ q := hro.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hclock : ContDiff ℝ ∞ clock := contDiff_fst.prodMk contDiff_snd.fst
  obtain ⟨Oa, hOa, hiO, _, ρ, hρ, hleft⟩ := incl.exists_contMDiffOn_retraction isOpen_univ
    (subset_univ _)
  -- the fixed compact jet set and the uniform coefficient domain
  let KJ : Set Jet := (range l ×ˢ KF) ×ˢ closedBall (0 : Point →L[ℝ] Feature) Bχ
  have hKJ : IsCompact KJ :=
    ((isCompact_range l.continuous).prod hKF).prod (isCompact_closedBall _ _)
  have hCenter : ∀ x ∈ KJ, Injective (vertical q (x.1, 0)) ∧ q (x.1, 0) ∈ Oa := by
    intro x hx
    obtain ⟨⟨-, hf⟩, -⟩ := hx
    have hV : vertical q (x.1, 0) = fiberDerivative readout (x.1.2, 0) := by
      have hQ := hasFDerivAt_fiberDerivative q (hq.differentiable (by simp) (x.1, 0))
      have hT := hasFDerivAt_fiberDerivative readout (hro.differentiable (by simp) (x.1.2, 0))
      simpa only [vertical, fiberDerivative] using hQ.unique hT
    rw [hV, (hroKF _ hf).1]
    refine ⟨?_, ?_⟩
    · obtain ⟨y, -, e, he⟩ := hKFact _ hf
      intro v w hvw
      apply e.injective
      apply incl.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y
      rwa [← he, ← he]
    · change readout (x.1.2, 0) ∈ Oa
      rw [(hroKF _ hf).2]
      obtain ⟨y, hy, -⟩ := hKFact _ hf
      rw [← hy]
      exact hiO (mem_range_self y)
  obtain ⟨U, r, hU, hKJU, hr, hrle, hDom⟩ := exists_uniformCoefficientDomain q hq hOa hKJ hCenter hrT
  -- the coefficients of the member
  let J := continuationSpatialAmbientStructure incl ρ D₀.complexStructure
  let XH := selectedContinuationAmbientHamiltonian incl ρ family
  let G := principal q clock J
  let H := zeroth q clock J XH
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ Oa) :=
    contDiffOn_continuationSpatialAmbientStructure incl ρ D₀.complexStructure hOa incl.contMDiff hρ
  have hXH : ContDiffOn ℝ ∞ XH (univ ×ˢ Oa) :=
    contDiffOn_selectedContinuationAmbientHamiltonian incl ρ family hω incl.contMDiff hρ
  obtain ⟨hG₀, hH₀⟩ := contDiffOn_coefficients q clock hq hclock hJ hXH
  have hBχ0 : (0 : ℝ) ≤ Bχ := (zero_le_one.trans (le_max_left _ _)).trans (le_max_right _ _)
  have hVert (f : Feature) (hf : f.2 ∈ KF) :
      (fderiv ℝ q (f, 0)).comp (ContinuousLinearMap.inr ℝ Feature Fibre) = f.2.2.2 := by
    have hQ := hasFDerivAt_fiberDerivative q (hq.differentiable (by simp) (f, 0))
    have hT := hasFDerivAt_fiberDerivative readout (hro.differentiable (by simp) (f.2, 0))
    have hV : fiberDerivative q (f, 0) = fiberDerivative readout (f.2, 0) := hQ.unique hT
    rw [← (hroKF _ hf).1, ← hV]
    rfl
  let A : FixedCoefficients (cobordismFixedBoundary_sphereProductInclusion D) Feature :=
    { radius := r
      radius_pos := hr
      domain := U
      domain_open := hU
      principal := fun p ↦ G (a₀, p)
      zeroth := fun p ↦ H (a₀, p)
      principal_smooth := (contDiffOn_coeff_freeze a₀ hG₀).mono hDom
      zeroth_smooth := (contDiffOn_coeff_freeze a₀ hH₀).mono hDom
      readout := q
      readout_smooth := hq
      featureSet := range l ×ˢ KF
      featureSet_compact := (isCompact_range l.continuous).prod hKF
      frameFeature := ⟨Prod.snd, continuous_snd⟩
      frameNormBound := Λ'
      featureSet_actual := fun f hf ↦ hKFact f.2 hf.2
      featureSet_frameNorm := fun f hf ↦ hΛ f.2 hf.2
      readout_injective := fun f hf ↦
        (hCenter (f, 0) ⟨hf, mem_closedBall_self hBχ0⟩).1
      jetBound := Bχ
      backgroundSet := KJ
      backgroundSet_eq := rfl
      backgroundSet_compact := hKJ
      backgroundSet_subset := hKJU
      readout_injective_ball := fun f hf v hv ↦ by
        have hm : (((f, 0) : Jet), v) ∈ U ×ˢ ball (0 : Fibre) r :=
          ⟨hKJU ⟨hf, mem_closedBall_self hBχ0⟩, hv⟩
        exact (hDom hm).1 }
  refine ⟨A, ℓ, hℓ, fun _ ↦ rfl, fun f hf ↦ hf.2,
    fun f hf ↦ ⟨(hroKF _ hf.2).2, hVert f hf.2⟩,
    fun P hP h₀ h₁ Fr hfeat hb₀ hb₁ hPd hFd input output hends a b hres ↦ ?_⟩
  obtain ⟨T, hTr, hTro⟩ := hTube P Fr.matrix Fr.frame Fr.matrix_eq hfeat hb₀ hb₁
  obtain ⟨S, hCompact, hRad, hMap, -, hEnds, hSides⟩ :=
    exists_nativeContinuationWeightedTube_retainingCompact incl j₀ j₁ P Fr.matrix Fr.frame
      Fr.matrix_eq h₀ h₁ hP Fr.matrix_smooth T r hr (hrle.trans hTr.ge) δ hδ
  -- the compact feature map of the centre and its uniform jet bound
  let pC : C(Square, Amb) := ⟨incl ∘ P, incl.contMDiff.continuous.comp P.continuous⟩
  have pSmooth : ContDiffOn ℝ ∞ (stripMap pC) Floer.closedStrip :=
    (incl.contMDiff.comp_contMDiffOn hP).contDiffOn
  let χc : C(Square, Feature) := ℓ.prodMk (cobordismFixedBoundaryFeature incl P Fr.matrix)
  let χ := stripMap χc
  have hBase : tC.prodMk (pC.prodMk Fr.matrix) = cobordismFixedBoundaryFeature incl P Fr.matrix :=
    rfl
  have hχ : ContDiffOn ℝ ∞ χ Floer.closedStrip :=
    ℓSmooth.prodMk (contDiffOn_cobordismFixedBoundary_physicalFeatures incl P Fr hP)
  have hχB : ∀ z ∈ Floer.closedStrip, ‖fderivWithin ℝ χ Floer.closedStrip z‖ ≤ Bχ := by
    intro z hz
    have h1 := norm_fderivWithin_stripMap_prodMk_le pC Fr.matrix pSmooth Fr.matrix_smooth hz
      (hPd z hz) (hFd z hz)
    have h2 := norm_fderivWithin_stripMap_prodMk_le tC (pC.prodMk Fr.matrix) tSmooth
      (pSmooth.prodMk Fr.matrix_smooth) hz (htB z hz) h1
    rw [hBase] at h2
    have hℓB : ‖fderivWithin ℝ (stripMap ℓ) Floer.closedStrip z‖ ≤ BL := by
      rw [hℓ]
      exact hBL z hz
    exact norm_fderivWithin_stripMap_prodMk_le ℓ
      (cobordismFixedBoundaryFeature incl P Fr.matrix) ℓSmooth
      (tSmooth.prodMk (pSmooth.prodMk Fr.matrix_smooth)) hz hℓB h2
  obtain ⟨bg, hbgMem, hbg⟩ := exists_jetBackground_mem χc hχ hχB
  have hbgKJ : ∀ z, bg z ∈ KJ := by
    intro z
    obtain ⟨⟨p, hp⟩, hball⟩ := hbgMem z
    refine ⟨?_, hball⟩
    rw [← hp]
    exact ⟨mem_range_self p.1, hfeat p⟩
  have hBgSmooth : ContDiffOn ℝ ∞ (fun z ↦ bg z) Floer.closedStrip :=
    (hχ.prodMk (hχ.fderivWithin (m := ∞) uniqueDiffOn_closedStrip_sections (by simp))).congr hbg
  have hBgDom : bg ∈ boundedCompositionDomain U :=
    mem_boundedCompositionDomain_of_mem hKJ.isClosed hKJU bg hbgKJ
  -- the native identification of the fixed coefficients
  have hRead (z : Point) (_ : z ∈ Floer.closedStrip) (x : Fibre) (hx : x ∈ ball 0 S.radius) :
      q (χ z, x) = incl (S.tube (z, x)) := by
    let p := (stripParameter z.1, chordParameter z.2)
    change readout (cobordismFixedBoundaryFeature incl P Fr.matrix p, x) = _
    rw [← hTro, ← T.exact_readout p x (ball_subset_ball (hRad.trans_le (hrle.trans hTr.ge)) hx),
      ← hCompact, S.compactTube_pullback]
  have hClock (z : Point) (hz : z ∈ Floer.closedStrip) :
      clock (χ z) = (continuationBoundedLength 1 z.1, z.2) :=
    Prod.ext (hl z.1) (congrArg Subtype.val (projIcc_of_mem zero_le_one hz))
  have hCoeffs (z : Point) (hz : z ∈ Floer.openStrip) (x : Fibre)
      (hx : x ∈ ball (0 : Fibre) S.radius) :
      G (a₀, bg z, x) = S.continuationPrincipalInFrame (family.data a₀) z x ∧
      H (a₀, bg z, x) = S.continuationZerothResidualInFrame (family.data a₀) z x := by
    have hcZ := Ioo_subset_Icc_self hz
    have hI : Injective (vertical q (χ z, x)) := by
      have hzU : bg z ∈ U := hKJU (hbgKJ z)
      have hx' : x ∈ ball (0 : Fibre) r := by rwa [hRad] at hx
      have hp : (bg z, x) ∈ domain q Oa := hDom (Set.mem_prod.2 ⟨hzU, hx'⟩)
      have hInjective : Injective (vertical q ((bg z).1, x)) := hp.1
      rw [hbg z hcZ] at hInjective
      exact hInjective
    rw [hbg z hcZ]
    exact coefficients_match_native q clock S incl ρ hOa incl.contMDiff hρ
      (fun p _ ↦ hiO (mem_range_self p)) hleft family χ hχ hq hClock hRead a₀ (z := z) hz
      (x := x) hx hI
  have hGK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) A.radius,
      A.principal (bg z, x) = S.continuationPrincipalInFrame (family.data a₀) z x :=
    fun z hz x hx ↦ (hCoeffs z hz x (by rw [hRad]; exact hx)).1
  have hFK : ∀ z ∈ Floer.openStrip, ∀ x ∈ ball (0 : Fibre) A.radius,
      A.zeroth (bg z, x) = S.continuationZerothResidualInFrame (family.data a₀) z x :=
    fun z hz x hx ↦ (hCoeffs z hz x (by rw [hRad]; exact hx)).2
  -- the brane tangents on smooth states
  have hSideTang := cobordismFixedBoundary_originalWeightedTube_sideTangents Fr T h₀ h₁ hδ S
    hCompact (le_min le_rfl (hRad.trans_le (hrle.trans hTr.ge)))
  have hBall (x) (hx : x ∈ S.core) : S.fullBoundedValue x ∈ ball 0 S.radius := by
    have hx' := S.core_subset_region hx
    rwa [S.region_eq_fullBoundedValue_preimage] at hx'
  -- the offset
  have hcontZ : ContinuousOn (fun y ↦ A.zeroth (y, 0)) KJ :=
    A.zeroth_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun y hy ↦ ⟨hKJU hy, mem_ball_self A.radius_pos⟩)
  have hres' : ∀ z ∈ Floer.openStrip, z.1 ∉ Icc a b →
      continuationNativeResidual (family.data a₀) (S.map 0) z = 0 := by
    rw [hMap]
    exact hres
  have hvanish := offset_vanish_of_window S (family.data a₀) bg A.zeroth
    (fun z hz x hx ↦ hFK z hz x (by rw [hRad] at hx; exact hx)) a b hres'
  obtain ⟨offset, hOff⟩ := exists_offset_of_window δ bg hKJ hbgKJ A.zeroth hcontZ a b hvanish
  have hχMem (p : Square) : χc p ∈ A.featureSet := ⟨mem_range_self _, hfeat p⟩
  -- forward boundary exactness at fibre points of the trace planes, at the fixed radius
  have hCh₀ : chordParameter (0 : ℝ) = chordStart := Subtype.ext (by norm_num [projIcc])
  have hCh₁ : chordParameter (1 : ℝ) = chordFinish := Subtype.ext (by norm_num [projIcc])
  have hLowFib : ∀ (s : ℝ) (v : Fibre), v ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ P Fr.frame h₀ h₁
      false s → v ∈ ball (0 : Fibre) A.radius → S.tube ((s, 0), v) ∈ range j₀ := by
    intro s v hp hv
    rw [← S.compactTube_pullback, hCompact]
    change T.tube ((stripParameter s, chordParameter (0 : ℝ)), v) ∈ range j₀
    rw [hCh₀]
    exact compactTube_lower_fibre Fr T h₀ h₁ s v hp (ball_subset_ball (hrle.trans hTr.ge) hv)
  have hUpFib : ∀ (s : ℝ) (v : Fibre), v ∈ cobordismFixedBoundaryTracePlanes j₀ j₁ P Fr.frame h₀ h₁
      true s → v ∈ ball (0 : Fibre) A.radius → S.tube ((s, 1), v) ∈ range j₁ := by
    intro s v hp hv
    rw [← S.compactTube_pullback, hCompact]
    change T.tube ((stripParameter s, chordParameter (1 : ℝ)), v) ∈ range j₁
    rw [hCh₁]
    exact compactTube_upper_fibre Fr T h₀ h₁ s v hp (ball_subset_ball (hrle.trans hTr.ge) hv)
  exact ⟨framedSectionAt_of_restored hδ (family.data a₀) A S hRad hMap (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun x t ↦ ⟨(hEnds x t).1.trans (hends t).1, (hEnds x t).2.trans (hends t).2⟩) hSides
    (fun x hx s v ↦ hSideTang.1 x hx (hBall x hx) s v)
    (fun x hx s v ↦ hSideTang.2 x hx (hBall x hx) s v)
    χc hχMem hχ (fun z hz x hx ↦ hRead z hz x (by rw [hRad]; exact hx))
    bg hbgKJ hbg hBgSmooth hGK hFK offset hOff hLowFib hUpFib, rfl⟩

end Uniform

end JainFirst.Unconditional.ContinuationBreakingFrames
