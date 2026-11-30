module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonRayCarrier
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonDiscs
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonDiscs
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighDiscs

/-! The entire transported unbroken top fibre, with an inverse on actual discs and rays. -/

public noncomputable section

open Filter Function Set TauCeti
open JainFirst.Floer
open scoped Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary HighUnary MiddleUnary MorseCarriers TopUnary TopCommonHalfTrajectory

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow

abbrev TopCommonInput (a : ℝ) (q : TrineLevel) :=
  TopCommonHalfTrajectory a (Ici 0) (mem_Ici.2 le_rfl) atTop q p₃

abbrev TopCommonOutput (a : ℝ) (q : TrineLevel) :=
  TopCommonHalfTrajectory a (Iic 0) (mem_Iic.2 le_rfl) atBot q p₃

private theorem far_atTop : ∀ᶠ t : ℝ in atTop, t ≤ -1 ∨ 1 ≤ t :=
  (eventually_ge_atTop (1 : ℝ)).mono (fun _ h ↦ Or.inr h)

private theorem far_atBot : ∀ᶠ t : ℝ in atBot, t ≤ -1 ∨ 1 ≤ t :=
  (eventually_le_atBot (-1 : ℝ)).mono (fun _ h ↦ Or.inl h)

private def unrotateInput (a : ℝ) {q : TrineLevel} (u : TopCommonInput a q) :
    ForwardEdge trineAdaptiveField ((topCommonTrineEquiv a).symm q) p₃ :=
  let e := transportEquiv (a := a) (node := (topCommonTrineEquiv a).symm q)
    (hzero := mem_Ici.2 le_rfl) (limit := p₃) isPreconnected_Ici (Ici_mem_atTop 0) far_atTop
  e.symm ((topCommonTrineEquiv a).apply_symm_apply q |>.symm ▸ u)

private def unrotateOutput (a : ℝ) {q : TrineLevel} (u : TopCommonOutput a q) :
    BackwardEdge trineAdaptiveField ((topCommonTrineEquiv a).symm q) p₃ :=
  let e := transportEquiv (a := a) (node := (topCommonTrineEquiv a).symm q)
    (hzero := mem_Iic.2 le_rfl) (limit := p₃) isPreconnected_Iic (Iic_mem_atBot 0) far_atBot
  e.symm ((topCommonTrineEquiv a).apply_symm_apply q |>.symm ▸ u)

/-- The native two-marked quotient uses input first and output second.
The phase is recovered from the source normalized at the unique interior
diagonal point. Both rays solve the data selected at this source phase. -/
structure TopCommonConfiguration (i : Fin 3) where
  phase : ℝ
  disc : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i)
  markedDomain : triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 disc) ⟨disc, rfl⟩ = topCommonSecondMark phase
  input : TopCommonInput (topCommonPhaseCut i phase) (DiscModuli.eval 0 disc)
  output : TopCommonOutput (topCommonPhaseCut i phase) (DiscModuli.eval 1 disc)

private theorem phaseAtBase {i : Fin 3}
    (d : DiscModuli (L := triangle) triangleProductStructure 2 (trineDiagonalBasis i))
    (p : TrineLevel) (h : DiscModuli.eval 0 d = p) :
    triangleTwoMarkedFibreEquiv i p ⟨d, h⟩ =
      triangleTwoMarkedFibreEquiv i (DiscModuli.eval 0 d) ⟨d, rfl⟩ := by
  subst p
  rfl

theorem TopCommonConfiguration.input_eval {i : Fin 3} (u : TopCommonConfiguration i) :
    DiscModuli.eval 0 u.disc = topCommonMarkedBase i u.phase := by
  let a := topCommonPhaseCut i u.phase
  let e := topCommonTrineEquiv a
  let p := e.symm (DiscModuli.eval 0 u.disc)
  have h := Flow.mem_stableSet.2 (HalfTrajectory.flow_tendsto trineAdaptiveField_adapted
    isPreconnected_Ici (unrotateInput a u.input) (Ici_mem_atTop 0))
  have heq : p = p₃ := input_start_eq_top ((trineAdaptive_same_stable 3 p).1 h)
  exact (e.apply_symm_apply (DiscModuli.eval 0 u.disc)).symm.trans (congrArg e heq)

/-- The marked quotient is forced by its actual input ray and stabilized
source, so the chosen representative is exhaustive at that phase. -/
theorem TopCommonConfiguration.disc_eq {i : Fin 3} (u : TopCommonConfiguration i) :
    u.disc = (topCommonMarkedOrbit i u.phase).val := by
  let p := topCommonMarkedBase i u.phase
  have h : DiscModuli.eval 0 u.disc = p := u.input_eval
  have hd : (⟨u.disc, h⟩ : TriangleTwoMarkedFibre i p) = topCommonMarkedOrbit i u.phase := by
    apply (triangleTwoMarkedFibreEquiv i p).injective
    rw [phaseAtBase, u.markedDomain, topCommonMarkedOrbit_phase]
  exact congrArg Subtype.val hd

theorem TopCommonConfiguration.phase_ne_break {i : Fin 3} (u : TopCommonConfiguration i) :
    u.phase ≠ axisA i := by
  let a := topCommonPhaseCut i u.phase
  have h := HalfTrajectory.flow_tendsto trineAdaptiveField_adapted isPreconnected_Iic
    (unrotateOutput a u.output) (Iic_mem_atBot 0)
  change Tendsto (fun t ↦ Φ t ((topCommonTrineEquiv a).symm (DiscModuli.eval 1 u.disc))) atBot (𝓝 p₃) at h
  rw [u.disc_eq, topCommonMarkedOrbit_output, Equiv.symm_apply_apply] at h
  exact (upperOrbit_output_unstable_top_iff i u.phase).1 (Flow.mem_unstableSet.2 h)

private theorem top_limit (l : Filter ℝ) : Tendsto (fun t ↦ Φ t p₃) l (𝓝 p₃) :=
  tendsto_const_nhds.congr (fun t ↦ (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero
    (trineShearMorsePoint_critical 3) t).symm)

def topCommonConfiguration (i : Fin 3) (s : TopPhaseFibre i) : TopCommonConfiguration i where
  phase := s.val
  disc := (topCommonMarkedOrbit i s.val).val
  markedDomain := (phaseAtBase _ _ (topCommonMarkedOrbit_input i s.val)).symm.trans
    (topCommonMarkedOrbit_phase i s.val)
  input := by
    rw [topCommonMarkedOrbit_input, topCommonMarkedBase]
    exact ofFlow (hzero := mem_Ici.2 le_rfl) (Ici_mem_atTop 0) far_atTop (top_limit atTop)
  output := by
    rw [topCommonMarkedOrbit_output]
    exact ofFlow (hzero := mem_Iic.2 le_rfl) (Iic_mem_atBot 0) far_atBot
      (Flow.mem_unstableSet.1 ((upperOrbit_output_unstable_top_iff i s.val).2 s.property))

private theorem configuration_ext {i : Fin 3} {u v : TopCommonConfiguration i}
    (hp : u.phase = v.phase) (hd : u.disc = v.disc) : u = v := by
  obtain ⟨s, d, hD, gi, go⟩ := u
  obtain ⟨t, e, hE, hi, ho⟩ := v
  change s = t at hp
  change d = e at hd
  subst t
  subst e
  rw [TopCommonHalfTrajectory.eq_of_same_node isPreconnected_Ici gi hi,
    TopCommonHalfTrajectory.eq_of_same_node isPreconnected_Iic go ho]

/-- The complete actual transported one-disc top fibre is equivalent to
the established unbroken physical phase fibre, with a literal inverse. -/
def topCommonConfigurationEquiv (i : Fin 3) : TopCommonConfiguration i ≃ TopPhaseFibre i where
  toFun u := ⟨u.phase, u.phase_ne_break⟩
  invFun := topCommonConfiguration i
  left_inv u := configuration_ext rfl u.disc_eq.symm
  right_inv _ := rfl

theorem topCommonConfiguration_phase (i : Fin 3) (s : TopPhaseFibre i) :
    (topCommonConfiguration i s).phase = s.val := by
  rfl

theorem TopCommonHalfTrajectory.curve_eq_transport {a : ℝ} {s : Set ℝ} {hzero : 0 ∈ s}
    {l : Filter ℝ} {q p limit : TrineLevel} (hConnected : IsPreconnected s)
    (hq : q = topCommonTrineEquiv a p) (u : TopCommonHalfTrajectory a s hzero l q limit)
    (t : s) : u.curve t = topCommonPhysicalRay a p t.val := by
  subst q
  have h := u.eqOn_transport hConnected t.property
  rwa [extendCurve_apply _ _ t.property] at h

theorem topCommonConfiguration_input_curve (i : Fin 3) (s : TopPhaseFibre i) (t : Ici (0 : ℝ)) :
    (topCommonConfiguration i s).input.curve t =
      topCommonPhysicalRay (topCommonPhaseCut i s.val) p₃ t.val := by
  apply TopCommonHalfTrajectory.curve_eq_transport isPreconnected_Ici
  exact topCommonMarkedOrbit_input i s.val

theorem topCommonConfiguration_output_curve (i : Fin 3) (s : TopPhaseFibre i) (t : Iic (0 : ℝ)) :
    (topCommonConfiguration i s).output.curve t =
      topCommonPhysicalRay (topCommonPhaseCut i s.val) ((upperOrbit i s.val).eval 0) t.val := by
  apply TopCommonHalfTrajectory.curve_eq_transport isPreconnected_Iic
  exact topCommonMarkedOrbit_output i s.val

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
