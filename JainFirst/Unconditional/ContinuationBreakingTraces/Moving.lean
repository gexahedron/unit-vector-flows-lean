module

public import JainFirst.Unconditional.ContinuationBreakingTraces.Compact
public import JainFirst.Unconditional.ContinuationBreakingFrames.MovingAssembly

/-!
# Boundary traces of the moving class (moving tracks)

Blueprint action `continuation-maps--breaking-boundary-traces` (lane `continuation_breaking_traces`),
constructor `selectedMoving`.

The moving branes are planar-gauge images of FIXED embedded branes: at the source position `c` the
lower brane is `movingEndBrane W forward (embeddingBrane j₀) chordStart c`, the image of `range j₀`
under the gauge `planarGaugeMotion W τ` with `τ = taperedGaugeClock forward (c, chordStart)`
(`mem_movingEndBrane_support_iff`), and the upper one is the analogous image of `range j₁` at
`chordFinish`. The retained readout is the physical readout of the fixed base readout
(`readout_eq`), and the clock component of the retained features is the same taper clock
(`features_eq`). The converse is proved for the pulled-back fibre map
`v ↦ planarGaugeMotion W (-τ) (tube.tube (z, v))` against the FIXED brane and the base readout over
the fixed compact set of base features (`gauged_side_iff`), with the SAME tubes, planes and moving
tracks of the retained family. Compact sets of boundary positions: the planar-gauge pullbacks of one
compact image of all long preglues (from `preglue_at`) intersected with the closed ranges `range j₀`,
`range j₁`.

Main theorems: `nonempty_boundaryTraces_of_movingBranes` (generic), `nonempty_negativeMovingBoundaryTraces`,
`nonempty_positiveMovingBoundaryTraces` (every member of `NegativeMovingFrames` /
`PositiveMovingFrames`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Module Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBreakingTraces

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]

local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Amb" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Base" => CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "Feature" => (Point × (ℝ × CobordismFixedBoundaryFeatures ((ℂ × (R² × R²)) × (D → R²))
  ((ℂ × (Vec3 × Vec3)) × (D → Vec3))))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

attribute [local instance] movingAssemblyBaseNormedGroup movingAssemblyBaseNormedSpace
  movingAssemblyFeatureNormedSpace movingAssemblyFeatureDerivativeNormedSpace
  movingAssemblyJetNormedSpace movingAssemblyJetProper

variable {rW : ℝ} {hrW : 0 < rW} (W : NativeCylindricalTestWindow hrW) (forward : Bool)

/-! ## The gauge -/

/-- The ambient planar motion by `-r` undoes the motion by `r`. -/
theorem planarGaugeAmbientMotion_neg_cancel (r : ℝ) (a : Amb) :
    planarGaugeAmbientMotion W (-r) (planarGaugeAmbientMotion W r a) = a := by
  rcases a with ⟨⟨z, a₀⟩, a₁⟩
  simp only [planarGaugeAmbientMotion, cylindricalTestComplexShear_add, neg_add_cancel]
  congr
  apply Complex.ext <;> simp [cylindricalTestComplexShear]

/-- **A point lies on the moving brane at a source position iff its gauge pullback lies on the
fixed brane.** -/
theorem mem_movingEndBrane_support_iff (B : BraneData IM Target) (t a : ChordInterval)
    (y : Target) :
    y ∈ (movingEndBrane W forward B t a).support ↔
      planarGaugeMotion W (-taperedGaugeClock forward (a, t)) y ∈ B.support := by
  constructor
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    change B.embedding n = planarGaugeMotion W (-taperedGaugeClock forward (a, t))
      (planarGaugeMotion W (taperedGaugeClock forward (a, t)) (B.embedding n))
    rw [planarGaugeMotion_add, neg_add_cancel, planarGaugeMotion_zero]
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change planarGaugeMotion W (taperedGaugeClock forward (a, t)) (B.embedding n) = y
    rw [hn, planarGaugeMotion_add, add_neg_cancel, planarGaugeMotion_zero]

/-- The derivative of a gauge diffeomorphism is injective. -/
theorem planarGaugeDiffeomorph_mfderiv_injective (r : ℝ) (p : Target) :
    Injective (mfderiv IM IM (planarGaugeDiffeomorph W r) p) := by
  intro a b h
  let Lp := (planarGaugeDiffeomorph W r).mfderivToContinuousLinearEquiv (by simp) p
  have he := Diffeomorph.mfderivToContinuousLinearEquiv_coe (planarGaugeDiffeomorph W r) (by simp)
    (x := p)
  exact Lp.injective ((DFunLike.congr_fun he a).trans (h.trans (DFunLike.congr_fun he b).symm))

/-- The embedding of a moving brane is injective. -/
theorem movingEndBrane_embedding_injective (B : BraneData IM Target) (hB : Injective B.embedding)
    (t a : ChordInterval) : Injective (movingEndBrane W forward B t a).embedding :=
  (planarGaugeDiffeomorph W (taperedGaugeClock forward (a, t))).injective.comp hB

/-- The differential of the embedding of a moving brane is injective. -/
theorem movingEndBrane_mfderiv_injective (B : BraneData IM Target)
    (hBs : ContMDiff B.model IM ∞ B.embedding)
    (hBD : ∀ y, Injective (mfderiv B.model IM B.embedding y)) (t a : ChordInterval)
    (y : B.carrier) :
    Injective (mfderiv (movingEndBrane W forward B t a).model IM
      (movingEndBrane W forward B t a).embedding y) := by
  let d := planarGaugeDiffeomorph (D := D) W (taperedGaugeClock forward (a, t))
  change Injective (mfderiv B.model IM (d ∘ B.embedding) y)
  rw [mfderiv_comp y (d.contMDiff.mdifferentiableAt (by simp)) (hBs.mdifferentiableAt (by simp))]
  intro p q hpq
  exact hBD y (planarGaugeDiffeomorph_mfderiv_injective W _ _ hpq)

/-! ## One boundary side through the gauge -/

section Side

/-- **One boundary side through the gauge.** Given the conclusion `H` of the uniform converse
(`exists_uniform_traceRadius`) for the fixed brane `B`, the base readout, a compact set `K'` of base
features and a compact set `Kb` of fixed-brane points: for a framed section of the moving class
(readout = physical readout of the base readout), a boundary point `z` whose feature carries the
clock `τ` and a base feature in `K'`, a plane `Q` of the brane's dimension and a target set `S` that
is the gauge image of the fixed brane (`hS`), into which the tube maps `Q` (`hfwd`, the frames field)
and whose pulled-back centre lies in `Kb`: on the ball of radius `r`, the tube point lies in `S` iff
the fibre vector lies in `Q`. -/
theorem gauged_side_iff (B : BraneData IM Target) {Kb : Set Target} {K' : Set Base}
    {baseReadout : Base × Fibre → Amb} {r : ℝ}
    {form : SmoothTwoForm IM Target} {A : FixedCoefficients incl Feature}
    (H : ∀ (f : Fibre → Target) (φ : Base) (Q : Submodule ℝ Fibre), φ ∈ K' →
      ContMDiffOn 𝓘(ℝ, Fibre) IM ∞ f (ball 0 A.radius) →
      InjOn f (ball 0 A.radius) →
      (∀ q ∈ ball (0 : Fibre) A.radius, Injective (mfderiv 𝓘(ℝ, Fibre) IM f q)) →
      (∀ q ∈ ball (0 : Fibre) A.radius, incl (f q) = baseReadout (φ, q)) →
      f 0 ∈ Kb →
      finrank ℝ Q = finrank ℝ B.modelSpace →
      (∀ q ∈ (Q : Set Fibre) ∩ ball 0 A.radius, f q ∈ B.support) →
      ∀ v ∈ ball (0 : Fibre) r, f v ∈ B.support → v ∈ Q)
    (hrr : r ≤ A.radius) (hread : A.readout = continuationPhysicalReadout W baseReadout)
    {K : ContinuationData form} {δ : ℝ} {lower upper : ChordInterval → Set Target}
    {lowerBrane upperBrane : ChordInterval → BraneData IM Target}
    {input output : C(ChordInterval, Target)} {centre : C(Square, Target)}
    (Ws : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    {z : Point} (hz : z ∈ Floer.closedStrip) {τ : ℝ} (hτ : (stripMap Ws.features z).2.1 = τ)
    (hK' : (stripMap Ws.features z).2.2 ∈ K')
    (Q : Submodule ℝ Fibre) (hdim : finrank ℝ Q = finrank ℝ B.modelSpace)
    (S : Set Target) (hS : ∀ y, y ∈ S ↔ planarGaugeMotion W (-τ) y ∈ B.support)
    (hfwd : ∀ q, q ∈ Q → q ∈ ball (0 : Fibre) A.radius → Ws.tube.tube (z, q) ∈ S)
    (hcentre : planarGaugeMotion W (-τ) (Ws.tube.tube (z, 0)) ∈ Kb) :
    ∀ v ∈ ball (0 : Fibre) r, (Ws.tube.tube (z, v) ∈ S ↔ v ∈ Q) := by
  intro v hv
  let d := planarGaugeDiffeomorph (D := D) W (-τ)
  let f : Fibre → Target := fun q ↦ d (Ws.tube.tube (z, q))
  constructor
  · intro hmem
    refine H f (stripMap Ws.features z).2.2 Q hK' ?_ ?_ ?_ ?_ hcentre hdim ?_ v hv
      ((hS _).1 hmem)
    · exact d.contMDiff.comp_contMDiffOn (fibre_contMDiffOn Ws hz)
    · intro a ha b hb hab
      exact fibre_injOn Ws z ha hb (d.injective hab)
    · intro q hq
      have hfq : MDifferentiableAt 𝓘(ℝ, Fibre) IM (fun v ↦ Ws.tube.tube (z, v)) q :=
        (((fibre_contMDiffOn Ws hz) q hq).contMDiffAt (isOpen_ball.mem_nhds hq)).mdifferentiableAt
          (by simp)
      have hdq : MDifferentiableAt IM IM d (Ws.tube.tube (z, q)) :=
        d.contMDiff.mdifferentiableAt (by simp)
      change Injective (mfderiv 𝓘(ℝ, Fibre) IM (d ∘ fun v ↦ Ws.tube.tube (z, v)) q)
      rw [mfderiv_comp q hdq hfq]
      intro a b hab
      exact fibre_mfderiv_injective Ws z hq (planarGaugeDiffeomorph_mfderiv_injective W _ _ hab)
    · intro q hq
      change incl (planarGaugeMotion W (-τ) (Ws.tube.tube (z, q))) = _
      rw [← planarGaugeAmbientMotion_inclusion, fibre_readout Ws hz hq, hread]
      change planarGaugeAmbientMotion W (-τ) (planarGaugeAmbientMotion W
        (stripMap Ws.features z).2.1 (baseReadout ((stripMap Ws.features z).2.2, q))) = _
      rw [hτ, planarGaugeAmbientMotion_neg_cancel]
    · intro q hq
      exact (hS _).1 (hfwd q hq.1 hq.2)
  · intro hvQ
    exact hfwd v hvQ (ball_subset_ball hrr hv)

end Side

/-! ## A family with moving branes -/

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- **Boundary traces of an admissible family with moving branes.** For an admissible retained family
`T` read by the full edge-first inclusion whose lower and upper branes are the moving gauge images
of the fixed embedded branes `j₀`, `j₁` (closed ranges), whose readout is the physical readout of a
fixed smooth base readout with the frame matrix as vertical derivative at the centre of every fixed
feature, whose features carry the taper clock, and whose centres eventually lie in one compact set:
the boundary traces `BreakingBoundaryTraces T`. -/
theorem nonempty_boundaryTraces_of_movingBranes
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {form : SmoothTwoForm IM Target} {K : ContinuationData form} {δ : ℝ}
    {lower upper : ChordInterval → Set Target} {input output : C(ChordInterval, Target)}
    {preglue : ℝ → C(Square, Target)}
    (T : BreakingFrameFamily incl Feature K δ lower upper
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish)
      input output preglue)
    (baseReadout : Base × Fibre → Amb) (hb : ContDiff ℝ ∞ baseReadout)
    (hread : T.coefficients.readout = continuationPhysicalReadout W baseReadout)
    (hframe : ∀ f, T.coefficients.frameFeature f = f.2.2)
    (hcentre : ∀ f ∈ T.coefficients.featureSet,
      (fderiv ℝ baseReadout (f.2.2, 0)).comp (ContinuousLinearMap.inr ℝ Base Fibre) = f.2.2.2.2)
    (hclock : ∀ (R : ℝ) (hR : T.start ≤ R) (q : Square),
      ((T.frames R hR).features q).2.1 = taperedGaugeClock forward q)
    {KP : Set Target} (hKP : IsCompact KP)
    (hKPev : ∀ᶠ R : ℝ in atTop, ∀ p : Square, preglue R p ∈ KP) :
    Nonempty (BreakingBoundaryTraces T) := by
  let A := T.coefficients
  let L₀ := cobordismFixedBoundary_embeddingBrane j₀
  let L₁ := cobordismFixedBoundary_embeddingBrane j₁
  have _ : L₀.model.Boundaryless := inferInstanceAs I₀.Boundaryless
  have _ : L₁.model.Boundaryless := inferInstanceAs I₁.Boundaryless
  have _ : IsManifold L₀.model ∞ L₀.carrier := inferInstanceAs (IsManifold I₀ ∞ N₀)
  have _ : IsManifold L₁.model ∞ L₁.carrier := inferInstanceAs (IsManifold I₁ ∞ N₁)
  have hL₀ : IsSmoothEmbedding L₀.model IM ∞ L₀.embedding := j₀.isSmoothEmbedding
  have hL₁ : IsSmoothEmbedding L₁.model IM ∞ L₁.embedding := j₁.isSmoothEmbedding
  let Kv := pullbackImage W forward KP
  have hKv : IsCompact Kv := isCompact_pullbackImage W forward hKP
  let K' : Set Base := (fun f : Feature ↦ f.2.2) '' A.featureSet
  have hK' : IsCompact K' := A.featureSet_compact.image (continuous_snd.comp continuous_snd)
  have hinj : ∀ φ ∈ K',
      Injective ((fderiv ℝ baseReadout (φ, 0)).comp (ContinuousLinearMap.inr ℝ Base Fibre)) := by
    rintro _ ⟨f, hf, rfl⟩
    rw [hcentre f hf]
    obtain ⟨x, -, e, he⟩ := A.featureSet_actual f hf
    rw [hframe] at he
    intro a b hab
    apply e.injective
    apply (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isImmersion.mfderiv_injective
      (by simp) x
    rw [← he, ← he]
    exact hab
  obtain ⟨r₀, hr₀, hr₀le, H₀⟩ := exists_uniform_traceRadius incl
    (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isEmbedding L₀ hL₀ baseReadout
    hb hK' hinj (hKv.inter_right hclosed₀) inter_subset_right A.radius_pos
  obtain ⟨r₁, hr₁, hr₁le, H₁⟩ := exists_uniform_traceRadius incl
    (cobordismFixedBoundary_fullAmbientInclusion D).isSmoothEmbedding.isEmbedding L₁ hL₁ baseReadout
    hb hK' hinj (hKv.inter_right hclosed₁) inter_subset_right A.radius_pos
  obtain ⟨S, hS⟩ := eventually_atTop.1 hKPev
  refine ⟨{ radius := min r₀ r₁
            radius_pos := lt_min hr₀ hr₁
            radius_le := (min_le_left _ _).trans hr₀le
            start := max T.start S
            start_le := le_max_left _ _
            lower_iff := fun R hR s v hv ↦ ?_
            upper_iff := fun R hR s v hv ↦ ?_ }⟩
  · let hT : T.start ≤ R := (le_max_left _ _).trans hR
    let Ws := T.frames R hT
    have hz : ((s, 0) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
    let τ := taperedGaugeClock forward (stripParameter s, chordStart)
    have hτ : (stripMap Ws.features (s, 0)).2.1 = τ := by
      change ((T.frames R hT).features (stripParameter s, chordParameter 0)).2.1 = τ
      rw [hclock R hT, chordParameter_zero_eq]
    have hSet : ∀ y, y ∈ lower (stripParameter s) ↔ planarGaugeMotion W (-τ) y ∈ L₀.support := by
      intro y
      rw [← Ws.lower_support]
      exact mem_movingEndBrane_support_iff W forward L₀ chordStart (stripParameter s) y
    have hdim : finrank ℝ (Ws.planes false s) = finrank ℝ L₀.modelSpace :=
      finrank_planes_false Ws (movingEndBrane W forward L₀ chordStart (stripParameter s))
        (movingEndBrane_embedding_injective W forward L₀ j₀.isSmoothEmbedding.isEmbedding.injective
          _ _)
        (movingEndBrane_mfderiv_injective W forward L₀ j₀.contMDiff
          (fun y ↦ j₀.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y) _ _) s rfl
    have hc : planarGaugeMotion W (-τ) (Ws.tube.tube ((s, 0), 0)) ∈ Kv ∩ range j₀ := by
      refine ⟨?_, ?_⟩
      · rw [tube_zero_lower Ws]
        exact pullback_mem_pullbackImage W forward (hS R ((le_max_right _ _).trans hR))
          (stripParameter s, chordStart)
      · exact (hSet _).1 (Ws.lower_fibre s 0 (Ws.planes false s).zero_mem
          (mem_ball_self A.radius_pos))
    exact gauged_side_iff W L₀ H₀ hr₀le hread Ws hz hτ ⟨_, Ws.features_mem _, rfl⟩
      (Ws.planes false s) hdim (lower (stripParameter s)) hSet
      (fun q hq hqb ↦ Ws.lower_fibre s q hq hqb) hc v (ball_subset_ball (min_le_left _ _) hv)
  · let hT : T.start ≤ R := (le_max_left _ _).trans hR
    let Ws := T.frames R hT
    have hz : ((s, 1) : Point) ∈ Floer.closedStrip := by simp [Floer.closedStrip]
    let τ := taperedGaugeClock forward (stripParameter s, chordFinish)
    have hτ : (stripMap Ws.features (s, 1)).2.1 = τ := by
      change ((T.frames R hT).features (stripParameter s, chordParameter 1)).2.1 = τ
      rw [hclock R hT, chordParameter_one_eq]
    have hSet : ∀ y, y ∈ upper (stripParameter s) ↔ planarGaugeMotion W (-τ) y ∈ L₁.support := by
      intro y
      rw [← Ws.upper_support]
      exact mem_movingEndBrane_support_iff W forward L₁ chordFinish (stripParameter s) y
    have hdim : finrank ℝ (Ws.planes true s) = finrank ℝ L₁.modelSpace :=
      finrank_planes_true Ws (movingEndBrane W forward L₁ chordFinish (stripParameter s))
        (movingEndBrane_embedding_injective W forward L₁ j₁.isSmoothEmbedding.isEmbedding.injective
          _ _)
        (movingEndBrane_mfderiv_injective W forward L₁ j₁.contMDiff
          (fun y ↦ j₁.isSmoothEmbedding.isImmersion.mfderiv_injective (by simp) y) _ _) s rfl
    have hc : planarGaugeMotion W (-τ) (Ws.tube.tube ((s, 1), 0)) ∈ Kv ∩ range j₁ := by
      refine ⟨?_, ?_⟩
      · rw [tube_zero_upper Ws]
        exact pullback_mem_pullbackImage W forward (hS R ((le_max_right _ _).trans hR))
          (stripParameter s, chordFinish)
      · exact (hSet _).1 (Ws.upper_fibre s 0 (Ws.planes true s).zero_mem
          (mem_ball_self A.radius_pos))
    exact gauged_side_iff W L₁ H₁ hr₁le hread Ws hz hτ ⟨_, Ws.features_mem _, rfl⟩
      (Ws.planes true s) hdim (upper (stripParameter s)) hSet
      (fun q hq hqb ↦ Ws.upper_fibre s q hq hqb) hc v (ball_subset_ball (min_le_right _ _) hv)

/-- **Boundary traces of every negative moving breaking.** Every member `T` of `NegativeMovingFrames`
with the moving branes of the fixed embeddings `j₀`, `j₁` (closed ranges) has boundary traces; the
compact set of centres comes from `T.preglue_at`, the clock from `T.features_eq`, the readout from
`T.readout_eq` / `T.baseReadout_centre`. -/
theorem nonempty_negativeMovingBoundaryTraces
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {form : SmoothTwoForm IM Target} {K : ContinuationData form} {δ : ℝ}
    {lower upper : ChordInterval → Set Target} {P : StripData form} {L₀ L₁ : Set Target}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {input : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeMovingFrames W forward
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish) δ C w u) :
    Nonempty (BreakingBoundaryTraces T.toBreakingFrameFamily) := by
  obtain ⟨KP, hKP, hKPev⟩ := negative_compactImage_of_at C w u T.preglue_at
  exact nonempty_boundaryTraces_of_movingBranes W forward j₀ j₁ hclosed₀ hclosed₁
    T.toBreakingFrameFamily T.baseReadout T.baseReadout_smooth T.readout_eq T.frameFeature_eq
    (fun f hf ↦ (T.baseReadout_centre f hf).2)
    (fun R hR q ↦ by rw [T.features_eq R hR]; rfl) hKP hKPev

/-- **Boundary traces of every positive moving breaking** (as
`nonempty_negativeMovingBoundaryTraces`, for `PositiveMovingFrames`). -/
theorem nonempty_positiveMovingBoundaryTraces
    (j₀ : SmoothEmbedding I₀ IM ∞ N₀ Target) (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Target)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    {form : SmoothTwoForm IM Target} {K : ContinuationData form} {δ : ℝ}
    {lower upper : ChordInterval → Set Target} {P : StripData form} {L₀ L₁ : Set Target}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {output : C(ChordInterval, Target)} {x y : HamiltonianChord P L₀ L₁}
    {C : ChordFlowCoordinates P L₀ L₁ x.val V}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveMovingFrames W forward
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₀) chordStart)
      (movingEndBrane W forward (cobordismFixedBoundary_embeddingBrane j₁) chordFinish) δ C w u) :
    Nonempty (BreakingBoundaryTraces T.toBreakingFrameFamily) := by
  obtain ⟨KP, hKP, hKPev⟩ := positive_compactImage_of_at C w u T.preglue_at
  exact nonempty_boundaryTraces_of_movingBranes W forward j₀ j₁ hclosed₀ hclosed₁
    T.toBreakingFrameFamily T.baseReadout T.baseReadout_smooth T.readout_eq T.frameFeature_eq
    (fun f hf ↦ (T.baseReadout_centre f hf).2)
    (fun R hR q ↦ by rw [T.features_eq R hR]; rfl) hKP hKPev

end JainFirst.Unconditional.ContinuationBreakingTraces
