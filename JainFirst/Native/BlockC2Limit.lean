module

public import JainFirst.Native.BlockC2MeanValue
import all JainFirst.Native.BlockC2Bubbles
import all JainFirst.Native.BlockC2AreaAtlas
import all JainFirst.StripBubble2Native

/-!
# The concentration limit lies in the actual block target

The literal sphere-product inclusion is an isometry. Its closed range contains
the concentration limit, so locally uniform convergence in the ambient space
gives locally uniform convergence to an actual sphere-product map. Both closed
boundary labels pass to the limit. The same subsequence and concentration set
are retained; no further extraction or fixed class is assumed.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The actual product-sphere inclusion preserves the finite-product metric exactly. -/
theorem blockAmbient_isometry : Isometry blockAmbient :=
  Isometry.piMap (fun _ : Fin 3 ↦ (Subtype.val : UnitSphere → Vec3))
    (fun _ ↦ isometry_subtype_coe)

/-- Every bounded native sequence has a single finite concentration set and an actual
continuous target-valued limit off it, including both boundary labels and uniform
compact-set gradient bounds. Integral classes may vary arbitrarily. -/
theorem exists_block_native_concentration_subseq (t : ℝ) :
    ∃ ε > 0, ∀ {input output : Chord t} (u : ℕ → NativeInterface.Strip input output)
      {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → (Fin 3 → UnitSphere)),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * ε ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          ε ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        ContinuousOn v (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop
          (complexStrip \ ↑Z) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 0 → v z ∈ TiltedTorus.vertexTorus t) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 1 → v z ∈ trine) ∧
        ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
          ∃ C, ∀ n, ∀ z ∈ K,
            ‖fderivWithin ℝ (blockAmbient ∘ (u (σ n)).complexMap) complexStrip z‖ ≤ C := by
  classical
  obtain ⟨ε, hε, hsub⟩ := exists_block_concentration_subseq t
  refine ⟨ε, hε, ?_⟩
  intro input output u A hA
  obtain ⟨σ, Z, w, hσ, hZS, hcost, hmass, hw, himage, hval, hgrad⟩ := hsub u hA
  let S := complexStrip \ (Z : Set ℂ)
  let v (z : ℂ) : Fin 3 → UnitSphere :=
    if hz : z ∈ S then (himage hz).choose else fun _ ↦ roundSphereNorth
  have heq (z : ℂ) (hz : z ∈ S) : blockAmbient (v z) = w z := by
    dsimp only [v]
    rw [dite_eq_left hz]
    exact (himage hz).choose_spec
  have hv : ContinuousOn v S :=
    blockAmbient_isEmbedding.isInducing.continuousOn_iff.2
      (hw.congr fun z hz ↦ heq z hz)
  have hvlim : TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop S := by
    apply Metric.tendstoLocallyUniformlyOn_iff.2
    intro δ hδ z hz
    obtain ⟨T, hT, hn⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hval δ hδ z hz
    refine ⟨T ∩ S, inter_mem hT self_mem_nhdsWithin, hn.mono fun n hn y hy ↦ ?_⟩
    rw [← blockAmbient_isometry.dist_eq, heq y hy.2]
    exact hn y hy.1
  refine ⟨σ, Z, v, hσ, hZS, hcost, hmass, hv, hvlim, ?_, ?_, hgrad⟩
  · intro z hz hz₀
    apply (isCompact_iff_compactSpace.mpr (lowerSupport_compactSpace t)).isClosed.mem_of_tendsto
      (hvlim.tendsto_at hz)
    apply Eventually.of_forall
    intro n
    have he : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [hz₀]
    rw [he]
    exact (u (σ n)).complexMap_lower z.re
  · intro z hz hz₁
    apply (isCompact_iff_compactSpace.mpr upperSupport_compactSpace).isClosed.mem_of_tendsto
      (hvlim.tendsto_at hz)
    apply Eventually.of_forall
    intro n
    have he : z = (z.re : ℂ) + Complex.I := by
      apply Complex.ext <;> simp [hz₁]
    rw [he]
    exact (u (σ n)).complexMap_upper z.re

end JainFirst.Native.Slice.Block
