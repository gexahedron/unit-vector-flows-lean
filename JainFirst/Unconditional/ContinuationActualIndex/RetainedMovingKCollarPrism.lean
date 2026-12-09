module

public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKCollarPrismFold
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKCollarPrismCorrection

/-! One common literal prism for the two original collar maps. The two
labelled rows are fixed pointwise. The end trajectories are equal between
the two physical pushes, not necessarily fixed during either push. -/

@[expose] public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open Floer GraphTrace

set_option autoImplicit false
set_option Elab.async false

local notation "CI" => ChordInterval
local notation "Square" => ChordInterval × ChordInterval
local notation "Cube" => ChordInterval × (ChordInterval × ChordInterval)

private theorem prismChordParameter_coe (t : CI) : chordParameter (t : ℝ) = t :=
  projIcc_val zero_le_one t

def collarPrismBlend (a x y : CI) : CI :=
  chordParameter ((1 - (a : ℝ)) * (x : ℝ) + (a : ℝ) * (y : ℝ))

theorem continuous_collarPrismBlend {X : Type} [TopologicalSpace X]
    {a x y : X → CI} (ha : Continuous a) (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun z ↦ collarPrismBlend (a z) (x z) (y z)) := by
  let ha' := continuous_subtype_val.comp ha
  let hx' := continuous_subtype_val.comp hx
  let hy' := continuous_subtype_val.comp hy
  exact continuous_projIcc.comp
    (((continuous_const.sub ha').mul hx').add (ha'.mul hy'))

private theorem collarPrismBlend_start (x y : CI) :
    collarPrismBlend chordStart x y = x := by
  change chordParameter ((1 - (0 : ℝ)) * (x : ℝ) + 0 * (y : ℝ)) = x
  simpa only [sub_zero, one_mul, zero_mul, add_zero] using prismChordParameter_coe x

private theorem collarPrismBlend_finish (x y : CI) :
    collarPrismBlend chordFinish x y = y := by
  change chordParameter ((1 - (1 : ℝ)) * (x : ℝ) + 1 * (y : ℝ)) = y
  simpa only [sub_self, zero_mul, one_mul, zero_add] using prismChordParameter_coe y

private theorem collarPrismBlend_same (a x : CI) : collarPrismBlend a x x = x := by
  have h : (1 - (a : ℝ)) * (x : ℝ) + (a : ℝ) * (x : ℝ) = (x : ℝ) := by ring
  exact (congrArg chordParameter h).trans (prismChordParameter_coe x)

/-- The tapered shear fraction on the original transverse source. -/
def originalPrismTaperShear (t : CI) : CI := chordParameter (1 - (t : ℝ))

/-- The folded shear fraction, not a different choice of gauge. -/
def originalPrismFoldShear (t : CI) : CI := chordParameter (literalPrismFoldShear t)

theorem continuous_originalPrismTaperShear : Continuous originalPrismTaperShear :=
  continuous_projIcc.comp (continuous_const.sub continuous_subtype_val)

theorem continuous_literalPrismFoldChord : Continuous literalPrismFoldChord :=
  continuous_projIcc.comp
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const)

theorem continuous_originalPrismFoldShear : Continuous originalPrismFoldShear :=
  continuous_projIcc.comp
    ((continuous_const.sub (continuous_const.mul continuous_subtype_val)).max continuous_const)

theorem originalPrismTaperShear_val (t : CI) :
    (originalPrismTaperShear t : ℝ) = 1 - (t : ℝ) := by
  have ht : 1 - (t : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [t.property.2], by linarith [t.property.1]⟩
  exact congrArg Subtype.val (projIcc_of_mem zero_le_one ht)

theorem originalPrismFoldShear_val (t : CI) :
    (originalPrismFoldShear t : ℝ) = literalPrismFoldShear t :=
  congrArg Subtype.val (projIcc_of_mem zero_le_one (literalPrismFoldShear_mem t))

private theorem originalPrismTaperShear_start :
    originalPrismTaperShear chordStart = chordFinish := by
  change chordParameter (1 - (0 : ℝ)) = chordFinish
  simpa only [sub_zero] using prismChordParameter_coe chordFinish

private theorem originalPrismTaperShear_finish :
    originalPrismTaperShear chordFinish = chordStart := by
  change chordParameter (1 - (1 : ℝ)) = chordStart
  simpa only [sub_self] using prismChordParameter_coe chordStart

private theorem originalPrismFoldShear_start :
    originalPrismFoldShear chordStart = chordFinish := by
  change chordParameter (max (1 - 2 * (0 : ℝ)) 0) = chordFinish
  have h : max (1 - 2 * (0 : ℝ)) 0 = 1 := by
    calc
      max (1 - 2 * (0 : ℝ)) 0 = 1 - 2 * (0 : ℝ) := max_eq_left (by norm_num)
      _ = 1 := by norm_num
  simpa only [h] using prismChordParameter_coe chordFinish

private theorem originalPrismFoldShear_finish :
    originalPrismFoldShear chordFinish = chordStart := by
  change chordParameter (max (1 - 2 * (1 : ℝ)) 0) = chordStart
  have h : max (1 - 2 * (1 : ℝ)) 0 = 0 := max_eq_right (by norm_num)
  simpa only [h] using prismChordParameter_coe chordStart

private theorem literalPrismFoldChord_start :
    literalPrismFoldChord chordStart = chordStart := by
  change chordParameter (max (2 * (0 : ℝ) - 1) 0) = chordStart
  have h : max (2 * (0 : ℝ) - 1) 0 = 0 := max_eq_right (by norm_num)
  simpa only [h] using prismChordParameter_coe chordStart

private theorem literalPrismFoldChord_finish :
    literalPrismFoldChord chordFinish = chordFinish := by
  change chordParameter (max (2 * (1 : ℝ) - 1) 0) = chordFinish
  have h : max (2 * (1 : ℝ) - 1) 0 = 1 := by
    calc
      max (2 * (1 : ℝ) - 1) 0 = 2 * (1 : ℝ) - 1 := max_eq_left (by norm_num)
      _ = 1 := by norm_num
  simpa only [h] using prismChordParameter_coe chordFinish

/-- A simultaneous interpolation in just the transverse parameter and
the applied shear fraction. The longitudinal coordinate stays literal. -/
def originalCollarPrism : C(CI × Square, Cube) := by
  refine ⟨fun p ↦ (p.2.1,
    (collarPrismBlend p.1 p.2.2 (literalPrismFoldChord p.2.2),
      collarPrismBlend p.1 (originalPrismTaperShear p.2.2) (originalPrismFoldShear p.2.2))), ?_⟩
  have hs : Continuous (fun p : CI × Square ↦ p.2.1) := continuous_fst.comp continuous_snd
  have ht : Continuous (fun p : CI × Square ↦ p.2.2) := continuous_snd.comp continuous_snd
  exact hs.prodMk ((continuous_collarPrismBlend continuous_fst ht
    (continuous_literalPrismFoldChord.comp ht)).prodMk
      (continuous_collarPrismBlend continuous_fst
        (continuous_originalPrismTaperShear.comp ht) (continuous_originalPrismFoldShear.comp ht)))

theorem originalCollarPrism_start (s t : CI) :
    originalCollarPrism (chordStart,(s,t)) = (s,(t,originalPrismTaperShear t)) := by
  simp only [originalCollarPrism, ContinuousMap.coe_mk, collarPrismBlend_start]

theorem originalCollarPrism_finish (s t : CI) :
    originalCollarPrism (chordFinish,(s,t)) =
      (s,(literalPrismFoldChord t,originalPrismFoldShear t)) := by
  simp only [originalCollarPrism, ContinuousMap.coe_mk, collarPrismBlend_finish]

theorem originalCollarPrism_lower (τ s : CI) :
    originalCollarPrism (τ,(s,chordStart)) = (s,(chordStart,chordFinish)) := by
  simp only [originalCollarPrism, ContinuousMap.coe_mk, literalPrismFoldChord_start,
    originalPrismTaperShear_start, originalPrismFoldShear_start, collarPrismBlend_same]

theorem originalCollarPrism_upper (τ s : CI) :
    originalCollarPrism (τ,(s,chordFinish)) = (s,(chordFinish,chordStart)) := by
  simp only [originalCollarPrism, ContinuousMap.coe_mk, literalPrismFoldChord_finish,
    originalPrismTaperShear_finish, originalPrismFoldShear_finish, collarPrismBlend_same]

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)

/-- Read the exact physical map using its own clock on the two unchanged
longitudinal ends and on the whole interior. -/
def originalCollarPrismPush {clock : CI → ℝ} (hclock : Continuous clock) (u : C(Square,M)) :
    C(Cube,M) :=
  ⟨fun p ↦ planarGaugeMotion W (-((p.2.2 : ℝ) * clock p.1)) (u (p.1,p.2.1)),
    (contMDiff_planarGaugeMotion W).continuous.comp
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).mul
        (hclock.comp continuous_fst)).neg.prodMk
          (u.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))))⟩

/-- The first slice is exactly the analytic selected tapered centre. -/
theorem originalCollarPrismPush_start_selected (forward : Bool) (u : C(Square,M)) :
    (originalCollarPrismPush W (continuous_movingBoundaryClock forward) u).comp
      (collarPrismSlice originalCollarPrism chordStart) = planarGaugePullbackCenter W forward u := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change originalCollarPrismPush W (continuous_movingBoundaryClock forward) u
    (originalCollarPrism (chordStart,(s,t))) = _
  rw [originalCollarPrism_start]
  change planarGaugeMotion W (-((originalPrismTaperShear t : ℝ) * movingBoundaryClock forward s))
    (u (s,t)) = planarGaugeMotion W (-taperedGaugeClock forward (s,t)) (u (s,t))
  simp only [originalPrismTaperShear_val, taperedGaugeClock]

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D D' : ContinuationData form}
  {lower upper lower' upper' : CI → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(CI,CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {clock clock' : CI → ℝ}

/-- The last slice is exactly the actual unflattened A1 collar, with its
full original lower label and its original clock. -/
theorem originalCollarPrismPush_finish_actual (hclock : Continuous clock)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hLower : ∀ c, lower c = cobordismFixedBoundaryLower
      (PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile (clock c)) L) :
    (originalCollarPrismPush W hclock u.map).comp (collarPrismSlice originalCollarPrism chordFinish) =
      actualCollaredSquare W hclock u L hLower := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change originalCollarPrismPush W hclock u.map (originalCollarPrism (chordFinish,(s,t))) = _
  rw [originalCollarPrism_finish]
  change planarGaugeMotion W (-((originalPrismFoldShear t : ℝ) * clock s))
    (u.map (s,literalPrismFoldChord t)) = actualCollaredSquare W hclock u L hLower (s,t)
  rw [originalPrismFoldShear_val]
  exact (actualCollaredSquare_eq_literalPrismFold W hclock u L hLower s t).symm

/-- Equality between paired *whole* end homotopies. Only clock values at
the two ends are identified. The arguments of the two full chords range over
their entire literal interval and do not reduce to the corner marks. -/
theorem originalCollarPrismPush_pair_end_eq (hclock : Continuous clock)
    (hclock' : Continuous clock') (u : ContinuationStrip D lower upper input output)
    (v : ContinuationStrip D' lower' upper' input output)
    (hStart : clock chordStart = clock' chordStart)
    (hFinish : clock chordFinish = clock' chordFinish) :
    (∀ τ t : CI, originalCollarPrismPush W hclock u.map (originalCollarPrism (τ,(chordStart,t))) =
      originalCollarPrismPush W hclock' v.map (originalCollarPrism (τ,(chordStart,t)))) ∧
    (∀ τ t : CI, originalCollarPrismPush W hclock u.map (originalCollarPrism (τ,(chordFinish,t))) =
      originalCollarPrismPush W hclock' v.map (originalCollarPrism (τ,(chordFinish,t)))) := by
  have hLeft (q r : CI) : originalCollarPrismPush W hclock u.map (chordStart,(q,r)) =
      originalCollarPrismPush W hclock' v.map (chordStart,(q,r)) := by
    change planarGaugeMotion W (-((r : ℝ) * clock chordStart)) (u.map (chordStart,q)) =
      planarGaugeMotion W (-((r : ℝ) * clock' chordStart)) (v.map (chordStart,q))
    rw [hStart, u.atOutput q, v.atOutput q]
  have hRight (q r : CI) : originalCollarPrismPush W hclock u.map (chordFinish,(q,r)) =
      originalCollarPrismPush W hclock' v.map (chordFinish,(q,r)) := by
    change planarGaugeMotion W (-((r : ℝ) * clock chordFinish)) (u.map (chordFinish,q)) =
      planarGaugeMotion W (-((r : ℝ) * clock' chordFinish)) (v.map (chordFinish,q))
    rw [hFinish, u.atInput q, v.atInput q]
  constructor
  · intro τ t
    exact hLeft (originalCollarPrism (τ,(chordStart,t))).2.1
      (originalCollarPrism (τ,(chordStart,t))).2.2
  · intro τ t
    exact hRight (originalCollarPrism (τ,(chordFinish,t))).2.1
      (originalCollarPrism (τ,(chordFinish,t))).2.2

/-- The fixed lower prism row is read in the original outgoing lower
brane, not in a support chosen for this homotopy. -/
theorem originalCollarPrismPush_selected_lower
    (forward : Bool) (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hLower : ∀ s, lower s = cobordismFixedBoundaryLower (movingProfile W forward s) L)
    (s : CI) :
    originalCollarPrismPush W (continuous_movingBoundaryClock forward) u.map
      (s,(chordStart,chordFinish)) ∈ cobordismFixedBoundaryLower W.outgoingProfile L := by
  have hu : u.map (s,chordStart) ∈
      cobordismFixedBoundaryLower (movingProfile W forward s) L := by
    rw [← hLower s]
    exact u.atLower s
  have he := congrArg (fun f : C(Square,M) ↦ f (s,chordStart))
    (originalCollarPrismPush_start_selected W forward u.map)
  change originalCollarPrismPush W (continuous_movingBoundaryClock forward) u.map
    (originalCollarPrism (chordStart,(s,chordStart))) =
      planarGaugePullbackCenter W forward u.map (s,chordStart) at he
  rw [originalCollarPrism_lower] at he
  rw [he]
  exact planarGaugePullbackCenter_lower W forward u.map s L hu

/-- The upper row reads the same original full-product brane with zero
gauge motion. For the paper this is the actual carried upper support. -/
theorem originalCollarPrismPush_selected_upper
    (forward : Bool) (u : ContinuationStrip D lower upper input output)
    (U : Set M) (hUpper : ∀ s, upper s = U) (s : CI) :
    originalCollarPrismPush W (continuous_movingBoundaryClock forward) u.map
      (s,(chordFinish,chordStart)) ∈ U := by
  have he := congrArg (fun f : C(Square,M) ↦ f (s,chordFinish))
    (originalCollarPrismPush_start_selected W forward u.map)
  change originalCollarPrismPush W (continuous_movingBoundaryClock forward) u.map
    (originalCollarPrism (chordStart,(s,chordFinish))) =
      planarGaugePullbackCenter W forward u.map (s,chordFinish) at he
  rw [originalCollarPrism_upper] at he
  rw [he, planarGaugePullbackCenter_upper W forward u.map s, ← hUpper s]
  exact u.atUpper s

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.originalCollarPrismPush_finish_actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originalCollarPrismPush_finish_actual

/-- info: 'JainFirst.Pairwise.NativeCylindricalSelectedComparison.originalCollarPrismPush_pair_end_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms originalCollarPrismPush_pair_end_eq

end JainFirst.Pairwise.NativeCylindricalSelectedComparison
