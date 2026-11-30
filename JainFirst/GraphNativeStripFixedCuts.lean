module

public import JainFirst.GraphNativeStripProfiles
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.NativeStripShiftMass
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.Strip

/-! # Actual full slices of the selected translated Floer levels -/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {V E : Type} [Fintype E] {G : Graph V E}

local notation "modelS" => sphereProductModel (Dart E)
local notation "formS" => sphereProductForm (Dart E)
local notation "hω" => sphereProductForm_isSymplectic (Dart E)
local notation "L" X => V2.decoratedLabels G X

/-- The full original moving-frame slice near an extracted level converges
uniformly at every fixed unpunctured cut, including both labelled endpoints. -/
theorem GraphNativeStripProfile.tendsto_straightened_fixed_slice
    {P : StripData (I := modelS) formS} {X Y : Option V2.Label}
    {input output : HamiltonianChord (I := modelS) P (L X) (L Y)}
    {u : ℕ → Strip (I := modelS) (L₀ := L X) (L₁ := L Y) P input output}
    {c : ℕ → ℝ} {χ : ℝ}
    (p : GraphNativeStripProfile (G := G) (X := X) (Y := Y) u c χ) (s : ℝ)
    (hs : ∀ z ∈ p.concentration, z.re ≠ s) :
    Tendsto (fun n ↦ (chordFlowStraightenedStrip hω (u n)).slice (s + c n)) atTop
      (𝓝 ((chordFlowStraightenedStrip hω p.strip).slice s)) := by
  let j (t : ChordInterval) := (s : ℂ) + (t : ℝ) • Complex.I
  have hj : Continuous j := continuous_const.add (continuous_subtype_val.smul continuous_const)
  have hjRe (t : ChordInterval) : (j t).re = s := by simp [j, Complex.real_smul]
  have hjIm (t : ChordInterval) : (j t).im = (t : ℝ) := by simp [j, Complex.real_smul]
  let Z : Finset ℂ := GraphNativeStripProfile.concentration (G := G) (X := X) (Y := Y) p
  have hsub : MapsTo j univ (complexStrip \ (Z : Set ℂ)) := by
    intro t _
    change (j t).im ∈ Icc 0 1 ∧ j t ∉ Z
    refine ⟨by simpa only [hjIm] using t.property, fun h ↦ hs (j t) h (hjRe t)⟩
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_univ).1
    (p.straightened_convergence.comp j hsub hj.continuousOn)
  let A := chordFlowStraightenedData P hω
  have hread {a b : HamiltonianChord (I := modelS) A (L X) (chordFlow P 0 1 ⁻¹' L Y)}
      (v : Strip (I := modelS) (L₀ := L X) (L₁ := chordFlow P 0 1 ⁻¹' L Y) A a b)
      (t : ChordInterval) : v.complexMap (j t) = v.slice s t := by
    have hJ : Complex.equivRealProdCLM (j t) = (s, (t : ℝ)) :=
      Prod.ext (hjRe t) (hjIm t)
    change stripMap v.map (Complex.equivRealProdCLM (j t)) = v.map (stripParameter s, t)
    rw [hJ]
    change v.map (stripParameter s, chordParameter (t : ℝ)) = _
    rw [show chordParameter (t : ℝ) = t from projIcc_of_mem zero_le_one t.property]
  have hshift (n : ℕ) (t : ChordInterval) :
      (chordFlowStraightenedStrip hω ((u n).longitudinalShift (c n))).slice s t =
        (chordFlowStraightenedStrip hω (u n)).slice (s + c n) t := by
    have h := congrFun (stripMap_shift (u n) (c n)) (s, (t : ℝ))
    have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
    change ((u n).longitudinalShift (c n)).map (stripParameter s, chordParameter (t : ℝ)) =
      (u n).map (stripParameter (s + c n), chordParameter ((t : ℝ) + 0)) at h
    rw [add_zero, ht] at h
    exact congrArg (chordFlow P (t : ℝ) 0) h
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU ε hε] with n hn
  apply (ContinuousMap.dist_lt_iff hε).2
  intro t
  have he := hn t (mem_univ t)
  simp only [Function.comp_apply] at he
  rw [hread, hread, hshift] at he
  rw [dist_comm]
  exact he

end JainFirst.Floer.V4
