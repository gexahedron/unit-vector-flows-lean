module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacent
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryExtremeCollars
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryAdjacent
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryRoots
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonConfiguration
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers

/-! The entire actual shared top one-disc family is determined by its
stabilized source and has the same finite-break phases. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary HighUnary MiddleUnary MorseCarriers TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

abbrev SharedTopUnaryPhase (A : ℝ → ℝ) (i : Fin 3) :=
  {s : ℝ // basedBoundary i (sharedBinaryRoot (A s)) (sourcePhase s) ∈ (Φ).unstableSet p₃}

private theorem topInput_eval {A : ℝ → ℝ} {i : Fin 3}
    (u : SharedUnaryConfiguration A 3 3 i) :
    DiscModuli.eval 0 u.disc = sharedBinaryRoot (A u.phase) := by
  let m := sharedBinaryMove (A u.phase)
  change DiscModuli.eval 0 u.disc = m p₃
  have h := input_start_eq_top ((trineAdaptive_same_stable 3 _).1 u.input.original_stable)
  exact (m.apply_symm_apply _).symm.trans (congrArg m h)

private def topSharedOrbit {A : ℝ → ℝ} (i : Fin 3) (s : ℝ) :
    TriangleTwoMarkedFibre i (sharedBinaryRoot (A s)) :=
  triangleTwoMarkedOrbit i (sharedBinaryRoot (A s)) (sharedUnarySecondMark s)

private theorem topSharedOrbit_output {A : ℝ → ℝ} (i : Fin 3) (s : ℝ) :
    DiscModuli.eval 1 (topSharedOrbit (A := A) i s).val =
      basedBoundary i (sharedBinaryRoot (A s)) (sourcePhase s) := by
  have h := secondEvaluation_eq_based i (sharedBinaryRoot (A s)) (topSharedOrbit (A := A) i s)
  unfold topSharedOrbit at h
  rw [triangleTwoMarkedFibreEquiv_orbit] at h
  exact h

private def topSharedConfiguration {A : ℝ → ℝ} (i : Fin 3) (s : SharedTopUnaryPhase A i) :
    SharedUnaryConfiguration A 3 3 i where
  phase := s.val
  disc := (topSharedOrbit (A := A) i s.val).val
  markedDomain := (phaseAtBase _ _ (topSharedOrbit (A := A) i s.val).property).symm.trans
    (triangleTwoMarkedFibreEquiv_orbit _ _ _)
  input := by
    rw [(topSharedOrbit (A := A) i s.val).property]
    unfold sharedBinaryRoot
    apply SharedBinaryInputRay.ofStable
    apply Flow.mem_stableSet.2
    exact tendsto_const_nhds.congr (fun t ↦ (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero
      (trineShearMorsePoint_critical 3) t).symm)
  output := by
    rw [topSharedOrbit_output]
    exact HalfTrajectory.ofFlow trineAdaptiveField_adapted (Iic_mem_atBot 0) (Flow.mem_unstableSet.1 s.property)

/-- The phase gives a two-sided inverse on the actual normalized marked
quotient and its entire exterior solutions. -/
def sharedTopUnaryPhaseEquiv (A : ℝ → ℝ) (i : Fin 3) :
    SharedUnaryConfiguration A 3 3 i ≃ SharedTopUnaryPhase A i where
  toFun u := ⟨u.phase, by
    have h := u.output_unstable
    rwa [topInput_eval u] at h⟩
  invFun := topSharedConfiguration i
  left_inv u := by
    refine SharedUnaryConfiguration.ext_phase_disc ?_ ?_
    · rfl
    · have he : (⟨u.disc, topInput_eval u⟩ : TriangleTwoMarkedFibre i (sharedBinaryRoot (A u.phase))) =
          topSharedOrbit (A := A) i u.phase := by
        apply (triangleTwoMarkedFibreEquiv i _).injective
        rw [phaseAtBase, u.markedDomain]
        symm
        exact triangleTwoMarkedFibreEquiv_orbit _ _ _
      exact (congrArg Subtype.val he).symm
  right_inv _ := rfl

private theorem sharedTopUnary_zero (i : Fin 3) (s : ℝ) :
    basedBoundary i (sharedBinaryRoot 0) (sourcePhase s) ∈ (Φ).unstableSet p₃ ↔ s ≠ axisA i := by
  change basedBoundary i (sharedBinaryMove 0 p₃) (sourcePhase s) ∈ (Φ).unstableSet p₃ ↔ _
  rw [sharedBinaryMove_zero, ← upperOrbit_output_phase]
  exact upperOrbit_output_unstable_top_iff i s

/-- Every prescribed finite radius can be enlarged so that, for all diagonal
classes, the whole actual top one-disc branch has the original finite break
and both genuine shared shear collars. -/
theorem exists_sharedTopUnaryWholePhase (R₀ : ℝ) :
    ∃ R : ℝ, R₀ ≤ R ∧ 0 < R ∧
      (∀ (i : Fin 3) (s : ℝ),
        basedBoundary i (sharedBinaryRoot (sharedUnarySourceParameter R s)) (sourcePhase s) ∈
          (Φ).unstableSet p₃ ↔ s ≠ axisA i) ∧
      (∀ (i : Fin 3) (s : ℝ), R ≤ |s| → ∀ a ∈ Icc (-1 : ℝ) 1,
        (sharedBinaryMove a).symm (basedBoundary i p₀ (sourcePhase s)) ∈ (Φ).stableSet p₀ ∧
          basedBoundary i (sharedBinaryRoot a) (sourcePhase s) ∈ (Φ).unstableSet p₃) := by
  choose U hOpen hOne hCover using sharedUnaryExterior_collar
  let V : Set Circle := ⋂ j : Fin 3, U j
  have hn : V ∈ 𝓝 (1 : Circle) := (isOpen_iInter_of_finite hOpen).mem_nhds (mem_iInter.2 hOne)
  obtain ⟨L, hL⟩ := eventually_atBot.1 (sourcePhase_tendsto_top_collision_left.eventually hn)
  obtain ⟨T, hT⟩ := eventually_atTop.1 (sourcePhase_tendsto_top_collision_right.eventually hn)
  let R := max R₀ (max 1 (max (-L) T))
  have hR0 : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hRL : -L ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hRT : T ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hFar (s : ℝ) (hs : R ≤ |s|) : sourcePhase s ∈ V := by
    rcases le_total 0 s with hp | hp
    · rw [abs_of_nonneg hp] at hs
      exact hT s (hRT.trans hs)
    · rw [abs_of_nonpos hp] at hs
      exact hL s (by linarith only [hRL, hs])
  refine ⟨R, le_max_left _ _, hR0, ?_, fun i s hs a ha ↦
    hCover i a (sourcePhase s) ha (mem_iInter.1 (hFar s hs) i)⟩
  intro i s
  by_cases hc : |s| ≤ R
  · rw [sharedUnarySourceParameter_core _ _ hc]
    exact sharedTopUnary_zero i s
  · have hs : R ≤ |s| := (lt_of_not_ge hc).le
    have hw : sourcePhase s ∈ U i := mem_iInter.1 (hFar s hs) i
    have hOld := (sharedTopUnary_zero i s).1 ((hCover i 0 (sourcePhase s) (by norm_num) hw).2)
    have hNew := (hCover i (sharedUnarySourceParameter R s) (sourcePhase s)
      (sharedUnarySourceParameter_mem R s) hw).2
    exact ⟨fun _ ↦ hOld, fun _ ↦ hNew⟩

/-- The top geometry can enlarge the uniform adjacent-rigidity radius
before the shared source datum is fixed. -/
def sharedCommonCutoffRadius : ℝ := Classical.choose (exists_sharedTopUnaryWholePhase sharedUnaryRigidRadius)

theorem sharedCommonCutoffRadius_lower : sharedUnaryRigidRadius ≤ sharedCommonCutoffRadius :=
  (Classical.choose_spec (exists_sharedTopUnaryWholePhase sharedUnaryRigidRadius)).1

theorem sharedCommonCutoffRadius_pos : 0 < sharedCommonCutoffRadius :=
  (Classical.choose_spec (exists_sharedTopUnaryWholePhase sharedUnaryRigidRadius)).2.1

/-- The actual whole top one-disc fibre uses this same source datum.
It retains exactly the two open phase intervals of the original finite cut. -/
def sharedCommonTopUnaryEquiv (i : Fin 3) :
    SharedUnaryConfiguration (sharedUnarySourceParameter sharedCommonCutoffRadius) 3 3 i ≃ TopPhaseFibre i :=
  (sharedTopUnaryPhaseEquiv (sharedUnarySourceParameter sharedCommonCutoffRadius) i).trans
    ((Equiv.refl ℝ).subtypeEquiv (fun s ↦
      (Classical.choose_spec (exists_sharedTopUnaryWholePhase sharedUnaryRigidRadius)).2.2.1 i s))

theorem sharedCommonMinimum_collars (i : Fin 3) (s : ℝ) (hs : sharedCommonCutoffRadius ≤ |s|)
    (a : ℝ) (ha : a ∈ Icc (-1 : ℝ) 1) :
    (sharedBinaryMove a).symm (basedBoundary i p₀ (sourcePhase s)) ∈ (Φ).stableSet p₀ :=
  ((Classical.choose_spec (exists_sharedTopUnaryWholePhase sharedUnaryRigidRadius)).2.2.2 i s hs a ha).1

/-- The chosen cutoff equals the original datum on an open neighborhood
of each finite top Morse break. -/
theorem sharedCommonTop_finiteCore (i : Fin 3) : |axisA i| < sharedCommonCutoffRadius := by
  let a := sharedUnarySourceParameter sharedCommonCutoffRadius (axisA i)
  have h := (Classical.choose_spec (exists_sharedTopUnaryWholePhase sharedUnaryRigidRadius)).2.2
  by_contra! hn
  have hu := (h.2 i (axisA i) hn a (sharedUnarySourceParameter_mem _ _)).2
  exact ((h.1 i (axisA i)).1 hu) rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
