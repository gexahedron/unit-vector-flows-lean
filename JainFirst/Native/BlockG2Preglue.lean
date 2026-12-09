module

public import JainFirst.Native.BlockF2Branes
public import JainFirst.Native.BlockC2Geometry
public import JainFirst.StripGluingEnds
public import JainFirst.StripLevelsMatching
import all JainFirst.Native.BlockFEnds
import all JainFirst.Native.BlockFTangents
import all JainFirst.Floer.Strip

/-!
# Native boundary-preserving pregluing for the vertex block

SLF2 supplies the actual Lagrangian presentations and transverse tangent images.
SLC2 supplies the closed-strip equation and the exact finite metric energy. With
these results the integrated end and pregluing library supplies a common chart,
exponential end bounds and smooth boundary-preserving splicing. The inputs below
are actual native strips; no decay, chart or analytic realization premise is added.
-/

public noncomputable section

open Filter Function Manifold Module Set TauCeti JainFirst.Floer JainFirst.Floer.V4
open JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Slice.Block

private theorem native_end_limit {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) {p : Fin 3 → UnitSphere}
    (hinput : input.val = ContinuousMap.const _ p) :
    Tendsto (stripMap u.map) (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 p) := by
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    u.tendsto_slice_atInput) univ isCompact_univ
  rw [hinput] at h
  apply (tendsto_prod_principal_iff (F := fun s r : ℝ ↦ stripMap u.map (s, r))).mpr
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simpa only [Strip.slice_apply, stripMap, ContinuousMap.coe_const,
    chordParameter, projIcc_val, Function.comp_def, ← Function.const_def] using
      (tendstoUniformlyOn_univ.mp h)

private theorem native_start_limit {t : ℝ} {input output : Chord t}
    (u : NativeInterface.Strip input output) {p : Fin 3 → UnitSphere}
    (houtput : output.val = ContinuousMap.const _ p) :
    Tendsto (stripMap u.map) (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 p) := by
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    u.tendsto_slice_atOutput) univ isCompact_univ
  rw [houtput] at h
  apply (tendsto_prod_principal_iff (F := fun s r : ℝ ↦ stripMap u.map (s, r))).mpr
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simpa only [Strip.slice_apply, stripMap, ContinuousMap.coe_const,
    chordParameter, projIcc_val, Function.comp_def, ← Function.const_def] using
      (tendstoUniformlyOn_univ.mp h)

/-- The U1 native splice has a common chart, exponential `C¹` bounds and both curved
boundary conditions, for every pair of actual block strips with a common corner.
The spliced maps are smooth approximate solutions; correction is a separate step. -/
theorem exists_commonChart_pregluing {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) {input output : Chord t}
    (u : NativeInterface.Strip (cornerChord p) output)
    (v : NativeInterface.Strip input (cornerChord p)) :
    let n := finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1))
    ∃ (ψ : PartialDiffeomorph (sphereProductModel (Fin 3))
      𝓘(ℝ, BoundaryCoordinates n) (Fin 3 → UnitSphere) (BoundaryCoordinates n) ∞)
      (P₁ : Submodule ℝ (BoundaryCoordinates n)),
      p.val ∈ ψ.source ∧ ψ p.val = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (TiltedTorus.vertexTorus t) (boundaryPlane n) ∧
      ψ.toOpenPartialHomeomorph.IsImage trine P₁ ∧ Disjoint (boundaryPlane n) P₁ ∧
      ∃ δ > 0, ∃ C > 0,
        (∀ᶠ s : ℝ in atTop, ∀ r ∈ Icc (0 : ℝ) 1,
          stripMap u.map (s, r) ∈ ψ.source ∧
          ‖ψ (stripMap u.map (s, r))‖ +
            ‖fderivWithin ℝ (ψ ∘ stripMap u.map) closedStrip (s, r)‖ ≤
              C * Real.exp (-δ * s)) ∧
        (∀ᶠ s : ℝ in atBot, ∀ r ∈ Icc (0 : ℝ) 1,
          stripMap v.map (s, r) ∈ ψ.source ∧
          ‖ψ (stripMap v.map (s, r))‖ +
            ‖fderivWithin ℝ (ψ ∘ stripMap v.map) closedStrip (s, r)‖ ≤
              C * Real.exp (δ * s)) ∧
        ∀ᶠ R : ℝ in atTop,
          ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Fin 3)) ∞
            (StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
              (stripMap u.map) (stripMap v.map) R) closedStrip ∧
          (∀ s, StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
            (stripMap u.map) (stripMap v.map) R (s, 0) ∈ TiltedTorus.vertexTorus t) ∧
          ∀ s, StripGluing.chartPreglue ψ.toOpenPartialHomeomorph
            (stripMap u.map) (stripMap v.map) R (s, 1) ∈ trine := by
  obtain ⟨a, ha⟩ :=
    (range_lowerParam t |>.symm ▸ p.property.1 : p.val ∈ range (lowerParam t))
  obtain ⟨b, hb⟩ := (range_upperParam.symm ▸ p.property.2 : p.val ∈ range upperParam)
  have htrans : IsCompl
      (LinearMap.range
        (mfderiv LowerModel (sphereProductModel (Fin 3)) (lowerParam t) a).toLinearMap)
      (LinearMap.range
        (mfderiv UpperModel (sphereProductModel (Fin 3)) upperParam b).toLinearMap) := by
    rw [lowerParam_range_eq_tangent ht0 ht a (ha.symm ▸ p.property.2),
      upperParam_range_eq_tangent ht0 ht b (hb.symm ▸ p.property.1), ha, hb]
    exact vertex_mvfderiv_isCompl ht0 ht p.val p.property
  have hu₀ s : stripMap u.map (s, 0) ∈ range (lowerParam t) := by
    rw [range_lowerParam]
    exact u.atLower _
  have hu₁ s : stripMap u.map (s, 1) ∈ range upperParam := by
    rw [range_upperParam]
    exact u.atUpper _
  have hv₀ s : stripMap v.map (s, 0) ∈ range (lowerParam t) := by
    rw [range_lowerParam]
    exact v.atLower _
  have hv₁ s : stripMap v.map (s, 1) ∈ range upperParam := by
    rw [range_upperParam]
    exact v.atUpper _
  have hlimu := native_end_limit u (p := p.val) rfl
  have hlimv := native_start_limit v (p := p.val) rfl
  rw [← ha] at hlimu hlimv
  have hstrip : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp
  have h := StripGluing.exists_commonChart_pregluing_of_stripEnds
    (sphereProductForm_isSymplectic (Fin 3)) (productStructure_compatible (Fin 3))
    (lowerParam_lagrangian t) upperParam_lagrangian (ha.trans hb.symm) htrans
    (by simpa only [← hstrip] using u.smooth)
    (by simpa only [← hstrip] using v.smooth)
    (by simpa only [← hstrip] using strip_isPseudoholomorphicOn u)
    (by simpa only [← hstrip] using strip_isPseudoholomorphicOn v)
    hu₀ hu₁ hv₀ hv₁ hlimu hlimv
    (strip_metricEnergy_ne_top u) (strip_metricEnergy_ne_top v)
  simpa only [ha, range_lowerParam, range_upperParam, ← hstrip] using h

end JainFirst.Native.BlockG2
