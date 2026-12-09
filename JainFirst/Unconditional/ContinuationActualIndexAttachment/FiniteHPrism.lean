module

public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKCollarPrism
public import JainFirst.Unconditional.ContinuationRemovable.FiniteNeckGauge
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingClock

/-! Literal tapered inverse centres for the original finite-neck round trip.
Independent necks, including zero, keep the same complete physical ends. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open Floer _root_.JainFirst.Pairwise GraphTrace Pairwise.NativeCylindricalSelectedComparison
  Pairwise.NativeRelativeContinuationMoving ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

local notation "CI" => ChordInterval
local notation "Square" => ChordInterval × ChordInterval

variable {ι : Type} [Fintype ι] {R : ℝ} {hR : 0 < R}
  (W : NativeCylindricalTestWindow hR) (forward : Bool)

local notation "M" => CobordismFixedBoundaryAmbient (ι → UnitSphere)

/-- The auxiliary centre uses the original clock at the same source point. -/
def finiteHTaperedCenter (T : ℝ) (u : C(Square,M)) : C(Square,M) :=
  ⟨fun q ↦ planarGaugeMotion W (-((1-(q.2 : ℝ))*compactClock forward T q.1)) (u q),
    (contMDiff_planarGaugeMotion W).continuous.comp
      ((((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        ((continuous_compactClock forward T).comp continuous_fst)).neg).prodMk u.continuous)⟩

theorem finiteHTaperedCenter_apply (T : ℝ) (u : C(Square,M)) (q : Square) :
    finiteHTaperedCenter W forward T u q =
      planarGaugeMotion W (-((1-(q.2 : ℝ))*compactClock forward T q.1)) (u q) := rfl

/-- Exact readback on the whole closed strip, including both boundaries. -/
theorem finiteHTaperedCenter_readback (T : ℝ) (u : C(Square,M)) :
    EqOn (stripMap (finiteHTaperedCenter W forward T u))
      (fun z ↦ (finiteNeckInverseGraph W forward T (stripMap u) z).2) Floer.closedStrip := by
  intro z hz
  change planarGaugeMotion W (-((1-(chordParameter z.2 : ℝ))*
      compactClock forward T (stripParameter z.1))) (stripMap u z) =
    planarGaugeMotion W (-finiteNeckClockExtended forward T z) (stripMap u z)
  rw [finiteNeckClockExtended_on_strip forward T hz]

theorem finiteH_originalCollarPrism_start (T : ℝ) (u : C(Square,M)) :
    (originalCollarPrismPush W (continuous_compactClock forward T) u).comp
      (collarPrismSlice originalCollarPrism chordStart) = finiteHTaperedCenter W forward T u := by
  apply ContinuousMap.ext
  rintro ⟨s,t⟩
  change originalCollarPrismPush W (continuous_compactClock forward T) u
    (originalCollarPrism (chordStart,(s,t))) = _
  rw [originalCollarPrism_start]
  change planarGaugeMotion W (-((originalPrismTaperShear t : ℝ)*compactClock forward T s))
    (u (s,t)) = planarGaugeMotion W (-((1-(t : ℝ))*compactClock forward T s)) (u (s,t))
  rw [originalPrismTaperShear_val]

theorem finiteHTaperedCenter_sameEnds (T₀ T₁ : ℝ) (u v : C(Square,M))
    (hCopies : ∀ (d : Bool) t, u (if d then chordFinish else chordStart,t) =
      v (if d then chordFinish else chordStart,t)) :
    ∀ (d : Bool) t, finiteHTaperedCenter W forward T₀ u (if d then chordFinish else chordStart,t) =
      finiteHTaperedCenter W forward T₁ v (if d then chordFinish else chordStart,t) := by
  intro d t
  rw [finiteHTaperedCenter_apply,finiteHTaperedCenter_apply,hCopies d t]
  cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    compactClock_chordStart, compactClock_chordFinish]

variable {form : SmoothTwoForm
    (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel ι))
    (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {D : ContinuationData form} {lower upper : CI → Set (CobordismFixedBoundaryAmbient (ι → UnitSphere))}
  {input output : C(CI,CobordismFixedBoundaryAmbient (ι → UnitSphere))}

theorem finiteH_originalCollarPrism_lower (T : ℝ)
    (u : ContinuationStrip D lower upper input output)
    (L : Set ((UnitSphere × UnitSphere) × (ι → UnitSphere)))
    (hLower : ∀ s, lower s = cobordismFixedBoundaryLower
      (Pairwise.NativeRelativeContinuationMoving.profile W forward T s) L) (s : CI) :
    originalCollarPrismPush W (continuous_compactClock forward T) u.map
      (s,(chordStart,chordFinish)) ∈ cobordismFixedBoundaryLower W.outgoingProfile L := by
  change planarGaugeMotion W (-(1*compactClock forward T s)) (u.map (s,chordStart)) ∈ _
  rw [one_mul]
  apply (finiteNeck_planarGaugeMotion_lower_iff W forward T s _ L).mp
  rw [planarGaugeMotion_add,add_neg_cancel,planarGaugeMotion_zero,← hLower s]
  exact u.atLower s

theorem finiteH_originalCollarPrism_upper (T : ℝ)
    (u : ContinuationStrip D lower upper input output)
    (U : Set M) (hUpper : ∀ s, upper s = U) (s : CI) :
    originalCollarPrismPush W (continuous_compactClock forward T) u.map
      (s,(chordFinish,chordStart)) ∈ U := by
  change planarGaugeMotion W (-(0*compactClock forward T s)) (u.map (s,chordFinish)) ∈ U
  rw [zero_mul,neg_zero,planarGaugeMotion_zero,← hUpper s]
  exact u.atUpper s

end JainFirst.Unconditional.ContinuationActualIndexAttachment

