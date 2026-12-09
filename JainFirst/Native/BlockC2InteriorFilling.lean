module

public import JainFirst.Native.BlockC2LimitArea
public import JainFirst.CompactnessPunctureLimit
import all JainFirst.Native.BlockC2Higher
import all JainFirst.Native.BlockC2Geometry

/-!
# Simultaneous filling of the finite interior concentration set

Finite area and the literal equation give smooth local fillings. Finite-set
isolation makes those fillings agree on overlaps with the unchanged punctured
map. The single resulting map solves the actual block equation on the entire
open strip. This does not yet fill boundary concentration points or recover ends.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem block_local_interior_filling {Z : Finset ℂ}
    {v : ℂ → (Fin 3 → UnitSphere)}
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞ v
      ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z))
    (hCR : ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z,
      mfderiv 𝓘(ℝ, ℂ) vertexModel v z I = potentialProductStructure (Fin 3) (v z)
        (mfderiv 𝓘(ℝ, ℂ) vertexModel v z (1 : ℂ)))
    (ha : IntegrableOn (boundaryAreaDensity (sphereProductForm (Fin 3)) v univ)
      ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z))
    (z : ℂ) (hz : z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}) :
    ∃ (q : Fin 3 → UnitSphere) (r : ℝ), 0 < r ∧
      ball z r \ {z} ⊆ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z ∧
      ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞ (Function.update v z q) (ball z r) ∧
      ∀ w ∈ ball z r,
        mfderiv 𝓘(ℝ, ℂ) vertexModel (Function.update v z q) w I =
          potentialProductStructure (Fin 3) (Function.update v z q w)
            (mfderiv 𝓘(ℝ, ℂ) vertexModel (Function.update v z q) w (1 : ℂ)) := by
  classical
  let U := {w : ℂ | w.im ∈ Ioo (0 : ℝ) 1} ∩ (↑(Z.erase z) : Set ℂ)ᶜ
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_im).inter
    (Z.erase z).finite_toSet.isClosed.isOpen_compl
  have hzU : z ∈ U := ⟨hz, by simp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU z hzU
  have hsub : ball z r \ {z} ⊆ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ) := by
    intro w hw
    refine ⟨(hball hw.1).1, ?_⟩
    intro hwZ
    exact (hball hw.1).2 (Finset.mem_erase.2 ⟨by simpa using hw.2, hwZ⟩)
  obtain ⟨q, _, hsm, hcr⟩ := exists_contMDiffOn_update_of_finite_area
    (sphereProductForm_isSymplectic (Fin 3))
    (productStructure_compatible (Fin 3)).tames hr
    ((hs.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)).mono hsub)
    (fun w hw ↦ hCR w (hsub hw)) (ha.mono_set hsub)
  exact ⟨q, r, hr, hsub, hsm, hcr⟩

/-- Smooth finite-area solutions of the actual block equation extend simultaneously
over a finite set of interior punctures. All analytic inputs are explicit. -/
theorem exists_block_interior_filling {Z : Finset ℂ}
    {v : ℂ → (Fin 3 → UnitSphere)}
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞ v
      ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z))
    (hCR : ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z,
      mfderiv 𝓘(ℝ, ℂ) vertexModel v z I = potentialProductStructure (Fin 3) (v z)
        (mfderiv 𝓘(ℝ, ℂ) vertexModel v z (1 : ℂ)))
    (ha : IntegrableOn (boundaryAreaDensity (sphereProductForm (Fin 3)) v univ)
      ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ ↑Z)) :
    ∃ f : ℂ → (Fin 3 → UnitSphere),
      EqOn f v (complexStrip \ ↑Z) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) vertexModel ∞ f
        {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∧
      ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1},
        mfderiv 𝓘(ℝ, ℂ) vertexModel f z I = potentialProductStructure (Fin 3) (f z)
          (mfderiv 𝓘(ℝ, ℂ) vertexModel f z (1 : ℂ)) := by
  classical
  let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1}
  let P := Ω ∩ (Z : Set ℂ)
  have hrem (z : P) := block_local_interior_filling hs hCR ha z.val z.property.1
  choose q r hr hsub hsm hcr using hrem
  let f (z : ℂ) := if hz : z ∈ P then q ⟨z, hz⟩ else v z
  have heq : EqOn f v (complexStrip \ (Z : Set ℂ)) := by
    intro z hz
    exact dite_eq_right (fun h : z ∈ P ↦ hz.2 h.2)
  have hlocal (z : ℂ) (hz : z ∈ Ω) :
      ∃ g : ℂ → (Fin 3 → UnitSphere), f =ᶠ[𝓝 z] g ∧
        ContMDiffAt 𝓘(ℝ, ℂ) vertexModel ∞ g z ∧
        mfderiv 𝓘(ℝ, ℂ) vertexModel g z I = potentialProductStructure (Fin 3) (g z)
          (mfderiv 𝓘(ℝ, ℂ) vertexModel g z (1 : ℂ)) := by
    by_cases hZ : z ∈ Z
    · let x : P := ⟨z, hz, hZ⟩
      let g := Function.update v z (q x)
      have hfg : f =ᶠ[𝓝 z] g := by
        filter_upwards [ball_mem_nhds z (hr x)] with w hw
        by_cases hwz : w = z
        · subst w
          simp only [f, dite_eq_left (show z ∈ P from ⟨hz, hZ⟩), g, Function.update_self]
          rfl
        · have hwZ := (hsub x ⟨hw, by simpa using hwz⟩).2
          simp only [f, dite_eq_right (show w ∉ P from fun h ↦ hwZ h.2), g,
            Function.update_of_ne hwz]
      exact ⟨g, hfg, (hsm x).contMDiffAt
        (isOpen_ball.mem_nhds (mem_ball_self (hr x))),
        hcr x z (mem_ball_self (hr x))⟩
    · have hΩ : IsOpen (Ω \ (Z : Set ℂ)) :=
        (isOpen_Ioo.preimage continuous_im).sdiff Z.finite_toSet.isClosed
      have hzΩ : z ∈ Ω \ (Z : Set ℂ) := ⟨hz, hZ⟩
      have hfv : f =ᶠ[𝓝 z] v := by
        filter_upwards [hΩ.mem_nhds hzΩ] with w hw
        exact dite_eq_right (fun h : w ∈ P ↦ hw.2 h.2)
      exact ⟨v, hfv, hs.contMDiffAt (hΩ.mem_nhds hzΩ), hCR z hzΩ⟩
  refine ⟨f, heq, ?_, ?_⟩
  · intro z hz
    obtain ⟨g, he, hg, _⟩ := hlocal z hz
    exact (hg.congr_of_eventuallyEq he).contMDiffWithinAt
  · intro z hz
    obtain ⟨g, he, _, hg⟩ := hlocal z hz
    have hvz : f z = g z := he.self_of_nhds
    have hd := he.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := vertexModel)
    rw [hd, hvz]
    exact hg

end JainFirst.Native.Slice.Block
