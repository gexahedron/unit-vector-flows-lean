module

public import JainFirst.ParametricTransversality
public import TauCeti.Analysis.Fredholm.LevelSet.Parametric
import Mathlib.Topology.Bases

/-! Pullback of local Sard–Smale neighborhoods to one second-countable carrier. -/

public noncomputable section

open Filter Function Set TauCeti Topology TopologicalSpace
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {Z : Type*} [TopologicalSpace Z]
  {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- At each smooth actual zero the maintained local parametric theorem yields one
nowhere dense exceptional parameter set. Only continuity of its actual
coordinate reading at the center is needed to pull back that neighborhood. -/
theorem exists_nativeRelative_badParameterNeighborhood
    (param : Z → P) (read : Z → X) (f : X × P → Y) (c : Y) (good : Z → Prop)
    (z₀ : Z) (hP : ContinuousAt param z₀) (hRead : ContinuousAt read z₀)
    (hz : f (read z₀, param z₀) = c)
    (hCont : ContDiffAt ℝ ∞ f (read z₀, param z₀))
    (hFred : ((fderiv ℝ f (read z₀, param z₀)).comp (ContinuousLinearMap.inl ℝ X P)).IsFredholm)
    (hOnto : Surjective (fderiv ℝ f (read z₀, param z₀)))
    (hZero : ∀ᶠ z in 𝓝 z₀, f (read z, param z) = c)
    (hGood : ∀ᶠ z in 𝓝 z₀,
      Surjective (fderiv ℝ (fun x ↦ f (x, param z)) (read z)) → good z) :
    ∃ U ∈ 𝓝 z₀, ∃ B : Set P, IsNowhereDense B ∧
      ∀ z ∈ U, ¬ good z → param z ∈ B := by
  let w₀ : {q : X × P | f q = c} := ⟨(read z₀, param z₀), hz⟩
  obtain ⟨Q, hQ, B, hB, hBad⟩ := exists_mem_nhds_isNowhereDense_not_surjective_fderiv_comp_inl
    w₀ hCont hFred hOnto (by simp)
  rw [nhds_subtype_eq_comap] at hQ
  obtain ⟨V, hV, hVQ⟩ := mem_comap.1 hQ
  have hV' := (hRead.prodMk hP).preimage_mem_nhds hV
  have hDiff : ∀ᶠ z in 𝓝 z₀, DifferentiableAt ℝ f (read z, param z) :=
    (hRead.prodMk hP).tendsto.eventually
      (((hCont.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono
        fun _ h ↦ h.differentiableAt one_ne_zero)
  let U : Set Z := {z | (read z, param z) ∈ V ∧ f (read z, param z) = c ∧
    DifferentiableAt ℝ f (read z, param z) ∧
      (Surjective (fderiv ℝ (fun x ↦ f (x, param z)) (read z)) → good z)}
  have hU : U ∈ 𝓝 z₀ := by
    filter_upwards [hV', hZero, hDiff, hGood] with z hVz hz hd hg
    exact ⟨hVz, hz, hd, hg⟩
  refine ⟨U, hU, B, hB, fun z hz' hn ↦ ?_⟩
  let w : {q : X × P | f q = c} := ⟨(read z, param z), hz'.2.1⟩
  apply hBad w (hVQ hz'.1)
  intro hs
  apply hn
  refine hz'.2.2.2 ?_
  rw [JainFirst.fderiv_fixedParameter hz'.2.2.1]
  exact hs

omit [NormedSpace ℝ P] in
/-- Countably many of the genuine local neighborhoods cover the fixed carrier.
Their union of exceptional parameter sets is meager. -/
theorem residual_nativeRelative_good_of_local [SecondCountableTopology Z]
    (param : Z → P) (good : Z → Prop)
    (hLocal : ∀ z₀, ∃ U ∈ 𝓝 z₀, ∃ B : Set P, IsNowhereDense B ∧
      ∀ z ∈ U, ¬ good z → param z ∈ B) :
    (∀ᶠ p in residual P, ∀ z, param z = p → good z) ∧
      Dense {p | ∀ z, param z = p → good z} := by
  choose U hU B hB hBad using hLocal
  obtain ⟨T, hT, hCover⟩ := TopologicalSpace.countable_cover_nhds hU
  let N := ⋃ z ∈ T, B z
  have hN : IsMeagre N := isMeagre_biUnion hT fun z _ ↦ (hB z).isMeagre
  have hAll : ∀ᶠ p in residual P, ∀ z, param z = p → good z := by
    have hAvoid : Nᶜ ∈ residual P := hN
    filter_upwards [hAvoid] with p hp z hz
    by_contra hn
    have hc : z ∈ ⋃ z₀ ∈ T, U z₀ := hCover ▸ mem_univ z
    obtain ⟨z₀, hz₀, hzU⟩ := mem_iUnion₂.1 hc
    exact hp (mem_iUnion₂.2 ⟨z₀, hz₀, hz ▸ hBad z₀ z hzU hn⟩)
  exact ⟨hAll, dense_of_mem_residual hAll⟩

end JainFirst.Native.StripAnalysis
