module

public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKCollarPrism
public import JainFirst.Unconditional.ContinuationCollaredMaslov.ClosedDifference
public import JainFirst.Unconditional.ContinuationNativeClassLocalConstancy.Radial
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityData
public import JainFirst.Floer.SignedSquareHomotopy

/-! The original collared class throughout one retained native chart.
The radial path uses the same weighted tube.  Adjoining the literal original
collar to every map preserves the two entire exterior paths; no derivative
or index comparison is inferred from the zero-set homeomorphism. -/

@[expose] public noncomputable section

open CategoryTheory Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer Floer.V4 Analysis NativeInterface.V2 _root_.JainFirst.Pairwise GraphTrace
  Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeSelectedContinuationRegularity
  ContinuationData ContinuationNativeClassLocalConstancy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "CI" => ChordInterval
local notation "Square" => ChordInterval × ChordInterval

section WholeSides

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
  {Pminus Pplus : StripData form} {O K : Set M}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K}
  {δ : ℝ} {lower upper : CI → Set M}
  {lowerBrane upperBrane : CI → BraneData I M}
  {input output : C(CI,M)}

/-- The retained finite-source side readbacks and full chords already imply
the two physical side conditions on the entire compactified square. -/
theorem retainedNativeChart_fullSides
    (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output)
    (x : StripW1p δ C.planes 4) (hx : x ∈ C.tube.region) (s : CI) :
    C.tube.map x (s,chordStart) ∈ lower s ∧
      C.tube.map x (s,chordFinish) ∈ upper s := by
  by_cases h₀ : s = chordStart
  · subst s
    rw [(C.full_ends x chordStart).1,(C.full_ends x chordFinish).1,
      ← C.centre.atOutput chordStart,← C.centre.atOutput chordFinish]
    exact ⟨C.centre.atLower _,C.centre.atUpper _⟩
  by_cases h₁ : s = chordFinish
  · subst s
    rw [(C.full_ends x chordStart).2,(C.full_ends x chordFinish).2,
      ← C.centre.atInput chordStart,← C.centre.atInput chordFinish]
    exact ⟨C.centre.atLower _,C.centre.atUpper _⟩
  have hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne s.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne s.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
  have h := C.full_sides x hx (finiteStripParameter s)
  rwa [stripParameter_finiteStripParameter s hs] at h

end WholeSides

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (ι → R²))
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel ι))

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D D' : ContinuationData form} {lower upper : CI → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(CI,CobordismFixedBoundaryAmbient (ι → UnitSphere))} {clock : CI → ℝ}

/-- Adjoining the literal original collar preserves an actual homotopy
through the same moving tracks and the same complete ordered chord paths.
The gauge hypothesis is the geometric lower-track readback, not a class or
index assertion; the existing K and finite-H gauges provide it directly. -/
theorem actualCollaredClass_eq_of_fixed_clock_homotopy
    (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (v : ContinuationStrip D' lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))) (U : Set M)
    (hLower : ∀ s, lower s = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock s)) L)
    (hUpper : ∀ s, upper s = U)
    (hGauge : ∀ s y, planarGaugeMotion W (clock s) y ∈ lower s ↔
      y ∈ cobordismFixedBoundaryLower W.outgoingProfile L)
    (H : u.map.Homotopy v.map)
    (hSides : ∀ r s, H (r,(s,chordStart)) ∈ lower s ∧
      H (r,(s,chordFinish)) ∈ upper s)
    (hEnds : ∀ r t, H (r,(chordStart,t)) = output t ∧
      H (r,(chordFinish,t)) = input t) :
    actualCollaredClass W hclock u L U hLower hUpper =
      actualCollaredClass W hclock v L U hLower hUpper := by
  have hChord : Continuous literalPrismFoldChord :=
    continuous_projIcc.comp
      (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const)
  have hShear : Continuous literalPrismFoldShear :=
    (continuous_const.sub (continuous_const.mul continuous_subtype_val)).max continuous_const
  have hChord₀ : literalPrismFoldChord chordStart = chordStart := by
    change chordParameter (max (2 * (0 : ℝ) - 1) 0) = chordStart
    have h : max (2 * (0 : ℝ) - 1) 0 = 0 := max_eq_right (by norm_num)
    simpa only [h] using (projIcc_val zero_le_one chordStart)
  have hChord₁ : literalPrismFoldChord chordFinish = chordFinish := by
    change chordParameter (max (2 * (1 : ℝ) - 1) 0) = chordFinish
    have h : max (2 * (1 : ℝ) - 1) 0 = 1 := by norm_num
    simpa only [h] using (projIcc_val zero_le_one chordFinish)
  let F : C(CI × Square,M) :=
    ⟨fun q ↦ planarGaugeMotion W (-(literalPrismFoldShear q.2.2 * clock q.2.1))
        (H (q.1,(q.2.1,literalPrismFoldChord q.2.2))),
      (contMDiff_planarGaugeMotion W).continuous.comp
        (((hShear.comp (continuous_snd.comp continuous_snd)).mul
          (hclock.comp (continuous_fst.comp continuous_snd))).neg.prodMk
            (H.continuous.comp (continuous_fst.prodMk
              ((continuous_fst.comp continuous_snd).prodMk
                (hChord.comp (continuous_snd.comp continuous_snd))))))⟩
  let P : (actualCollaredSquare W hclock u L hLower).Homotopy
      (actualCollaredSquare W hclock v L hLower) :=
    { toContinuousMap := F
      map_zero_left := fun q ↦ by
        change planarGaugeMotion W (-(literalPrismFoldShear q.2 * clock q.1))
          (H (0,(q.1,literalPrismFoldChord q.2))) = _
        rw [H.apply_zero]
        exact (actualCollaredSquare_eq_literalPrismFold W hclock u L hLower q.1 q.2).symm
      map_one_left := fun q ↦ by
        change planarGaugeMotion W (-(literalPrismFoldShear q.2 * clock q.1))
          (H (1,(q.1,literalPrismFoldChord q.2))) = _
        rw [H.apply_one]
        exact (actualCollaredSquare_eq_literalPrismFold W hclock v L hLower q.1 q.2).symm }
  have hP (r s t : CI) : P (r,(s,t)) =
      planarGaugeMotion W (-(literalPrismFoldShear t * clock s))
        (H (r,(s,literalPrismFoldChord t))) := rfl
  let o : C(CI,M) := (actualCollaredSquare W hclock u L hLower).comp
    ⟨fun t ↦ (chordStart,t), continuous_const.prodMk continuous_id⟩
  let i : C(CI,M) := (actualCollaredSquare W hclock u L hLower).comp
    ⟨fun t ↦ (chordFinish,t), continuous_const.prodMk continuous_id⟩
  apply signedSquareClass_eq_of_fixed_end_homotopy
    (stripLabels (cobordismFixedBoundaryLower W.outgoingProfile L) U) false true
    _ _ _ _ _ _ P o i
  · intro r s
    rw [hP,hChord₀]
    have hShear₀ : literalPrismFoldShear (0 : CI) = 1 := by
      norm_num [literalPrismFoldShear]
    rw [hShear₀,one_mul]
    apply (hGauge s _).mp
    rw [planarGaugeMotion_add,add_neg_cancel,planarGaugeMotion_zero]
    exact (hSides r s).1
  · intro r s
    rw [hP,hChord₁]
    have hShear₁ : literalPrismFoldShear (1 : CI) = 0 := by
      norm_num [literalPrismFoldShear]
    rw [hShear₁,zero_mul,neg_zero,planarGaugeMotion_zero,← hUpper s]
    exact (hSides r s).2
  · intro r t
    change P (r,(chordStart,t)) = actualCollaredSquare W hclock u L hLower (chordStart,t)
    rw [hP,actualCollaredSquare_eq_literalPrismFold,
      (hEnds r (literalPrismFoldChord t)).1,u.atOutput]
  · intro r t
    change P (r,(chordFinish,t)) = actualCollaredSquare W hclock u L hLower (chordFinish,t)
    rw [hP,actualCollaredSquare_eq_literalPrismFold,
      (hEnds r (literalPrismFoldChord t)).2,u.atInput]

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  {D₀ : ContinuationData form} {Pminus Pplus : StripData form} {O K : Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {family : AdmissibleContinuationFamily D₀ Pminus Pplus O K} {δ : ℝ}
  {lowerBrane upperBrane : CI → BraneData
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}

/-- The actual original collared class at an off-centre representative
equals the class of this very chart's centre.  No new chart, clock, family,
weight, endpoint map or analytic state operator is selected. -/
theorem actualCollaredClass_eq_of_retained_region
    (hclock : Continuous clock)
    (C : RetainedNativeChart (Z := Z) family δ lower upper lowerBrane upperBrane input output)
    {a : HilbertParameters} (u : ContinuationStrip (family.data a) lower upper input output)
    {x : StripW1p δ C.planes 4} (hx : x ∈ C.tube.region) (hMap : C.tube.map x = u.map)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere))) (U : Set M)
    (hLower : ∀ s, lower s = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock s)) L)
    (hUpper : ∀ s, upper s = U)
    (hGauge : ∀ s y, planarGaugeMotion W (clock s) y ∈ lower s ↔
      y ∈ cobordismFixedBoundaryLower W.outgoingProfile L) :
    actualCollaredClass W hclock C.centre L U hLower hUpper =
      actualCollaredClass W hclock u L U hLower hUpper := by
  obtain ⟨Q,hQ⟩ := exists_radial_native_homotopy C.tube hx
  let H : C.centre.map.Homotopy u.map := Q.cast C.centre_map hMap
  have hH (r : CI) (q : Square) : H (r,q) = C.tube.map ((r : ℝ) • x) q := hQ r q
  apply actualCollaredClass_eq_of_fixed_clock_homotopy W hclock C.centre u L U
    hLower hUpper hGauge H
  · intro r s
    rw [hH,hH]
    exact retainedNativeChart_fullSides C _ (radial_mem_region C.tube hx r) s
  · intro r t
    rw [hH,hH]
    exact C.full_ends _ t

end JainFirst.Unconditional.ContinuationActualIndexAttachment
