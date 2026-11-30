module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.Native.SliceStationaryStrips
public import JainFirst.Native.BlockFEnds
public import TauCeti.Analysis.Fredholm.Restriction
import Mathlib.Analysis.Normed.Module.HahnBanach
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Sobolev
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Normed.Field.Basic

/-!
# Translation directions and genuine codimension-one block slices

A completed jet representing the actual longitudinal derivative of a nonstationary
native block strip is nonzero. Hahn--Banach therefore supplies a bounded normalized
slice functional. Its kernel has actual codimension one, and restriction of a Fredholm
operator to that kernel lowers its index by one. This proves the V2 sliced-index
acceptance under explicit Fredholm and translation-kernel hypotheses.

Membership of the geometric translation jet in the completion, realization of the
nonlinear quotient chart, and Fredholmness of the actual derivative remain open.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti
open JainFirst.Floer JainFirst.TiltedTorus
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

open NativeInterface.V2

/-- The literal V2 source is complete in the raw growing weighted jet norm. -/
instance completeSpace_stripW1p (δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (StripW1p δ planes p) :=
  Submodule.topologicalClosure.completeSpace _

/-- A jet representing the actual translation of a nonstationary native strip cannot
vanish. The sole realization hypothesis is the displayed almost-everywhere jet equality. -/
theorem strip_translation_jet_ne_zero {t : ℝ} {input output : Chord t}
    (u : Floer.Strip stripData input output) (hu : u.Nonstationary)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (frame : ∀ w, TangentSpace vertexModel (Floer.stripMap u.map w) ≃L[ℝ] CornerCoordinates)
    (orbit : StripW1p δ planes p)
    (hreal : (orbit.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ (fun w ↦ frame w
        (mfderiv 𝓘(ℝ, ℝ × ℝ) vertexModel (Floer.stripMap u.map) w (1, 0)))) :
    orbit ≠ 0 := by
  intro hzero
  have hder : ∀ᵐ w ∂volume.restrict Floer.openStrip,
      mfderiv 𝓘(ℝ, ℝ × ℝ) vertexModel (Floer.stripMap u.map) w (1, 0) = 0 := by
    subst orbit
    filter_upwards [hreal, Lp.coeFn_zero
      (CornerCoordinates × CornerCoordinates × CornerCoordinates) p
        (volume.restrict Floer.openStrip)] with w hw hz
    have hf := congrArg Prod.fst (hz.symm.trans hw)
    change 0 = Real.exp (δ * |w.1|) • frame w
      (mfderiv 𝓘(ℝ, ℝ × ℝ) vertexModel (Floer.stripMap u.map) w (1, 0)) at hf
    have he : frame w
        (mfderiv 𝓘(ℝ, ℝ × ℝ) vertexModel (Floer.stripMap u.map) w (1, 0)) = 0 :=
      (smul_eq_zero.mp hf.symm).resolve_left (Real.exp_ne_zero _)
    exact (frame w).injective (he.trans (map_zero _).symm)
  have henergy : u.energy = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hder,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with w hw hwin
    rw [u.density_eq_tame_square hwin, hw]
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  exact (nonstationary_strip_energy_pos u hu).ne' henergy

/-- The actual translation jet, whenever realized in the specified completion,
has a bounded real slice functional normalized to one. -/
theorem exists_strip_translation_slice {t : ℝ} {input output : Chord t}
    (u : Floer.Strip stripData input output) (hu : u.Nonstationary)
    (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ CornerCoordinates)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (frame : ∀ w, TangentSpace vertexModel (Floer.stripMap u.map w) ≃L[ℝ] CornerCoordinates)
    (orbit : StripW1p δ planes p)
    (hreal : (orbit.val : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ (fun w ↦ frame w
        (mfderiv 𝓘(ℝ, ℝ × ℝ) vertexModel (Floer.stripMap u.map) w (1, 0)))) :
    ∃ slice : StripW1p δ planes p →L[ℝ] ℝ, slice orbit = 1 := by
  have hn := norm_ne_zero_iff.mpr (strip_translation_jet_ne_zero u hu δ planes p
    frame orbit hreal)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ orbit hn
  refine ⟨‖orbit‖⁻¹ • ℓ, ?_⟩
  simp only [smul_apply, smul_eq_mul, hℓ, RCLike.ofReal_real_eq_id, id_eq,
    inv_mul_cancel₀ hn]

section SlicedOperator

variable {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ CornerCoordinates}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "W" => StripW1p δ planes p
local notation "Target" => StripLp (E := CornerCoordinates) p

/-- Normalization of the genuine orbit proves actual codimension one. -/
theorem strip_slice_codimension (slice : W →L[ℝ] ℝ) (orbit : W)
    (hnorm : slice orbit = 1) : finrank ℝ (W ⧸ slice.ker) = 1 := by
  have hsurj : Surjective slice := by
    intro a
    exact ⟨a • orbit, by rw [map_smul, hnorm, smul_eq_mul, mul_one]⟩
  simpa using (slice.toLinearMap.quotKerEquivOfSurjective hsurj).finrank_eq

/-- Subtracting the actual orbit component preserves the full linearized equation. -/
theorem strip_slice_surjective (fixed : W →L[ℝ] Target)
    (slice : W →L[ℝ] ℝ) (orbit : W) (hnorm : slice orbit = 1)
    (horbit : fixed orbit = 0) (honto : Surjective fixed) :
    Surjective (fixed.comp slice.ker.subtypeL) := by
  intro y
  obtain ⟨w, hw⟩ := honto y
  refine ⟨⟨w - slice w • orbit, ?_⟩, ?_⟩
  · change slice (w - slice w • orbit) = 0
    simp [hnorm]
  · change fixed (w - slice w • orbit) = y
    simp [horbit, hw]

/-- Exact V2 acceptance for a real codimension-one translation slice. Fredholmness
and annihilation of the realized orbit are the two explicit analytic premises. -/
theorem strip_slice_index_acceptance (fixed : W →L[ℝ] Target)
    (slice : W →L[ℝ] ℝ) (orbit : W) (hnorm : slice orbit = 1)
    (horbit : fixed orbit = 0) (hfred : fixed.IsFredholm) :
    StripIndexRealization (B := slice.ker) (F := Target)
      fixed slice orbit (ContinuousLinearEquiv.refl ℝ slice.ker)
      (fixed.comp slice.ker.subtypeL) (fixed.index - 1) := by
  have hsurj : Surjective slice := by
    intro a
    exact ⟨a • orbit, by rw [map_smul, hnorm, smul_eq_mul, mul_one]⟩
  have : FiniteDimensional ℝ (W ⧸ slice.ker) :=
    (slice.toLinearMap.quotKerEquivOfSurjective hsurj).symm.finiteDimensional
  have hinc := slice.ker.isFredholm_subtypeL slice.isClosed_ker
  have hs := hfred.comp hinc
  have hi := hfred.index_comp hinc
  have hi' : ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := W)
      slice.ker.subtypeL =
      -(finrank ℝ (W ⧸ slice.ker) : ℤ) := by
    rw [ContinuousLinearMap.index_of_injective (𝕜 := ℝ) (E := slice.ker) (F := W)
      slice.ker.subtypeL Subtype.val_injective,
      Submodule.toLinearMap_subtypeL, Submodule.range_subtype]
  change ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := Target)
    (fixed.comp slice.ker.subtypeL) = fixed.index +
    ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := W) slice.ker.subtypeL at hi
  rw [hi', strip_slice_codimension slice orbit hnorm] at hi
  simp only [Nat.cast_one, ← sub_eq_add_neg] at hi
  refine ⟨hnorm, horbit, ?_, hfred, hs, hi, hi.symm⟩
  ext w
  rfl

/-- At full index one, an onto Fredholm state operator becomes bijective on its
actual normalized slice. This is a linear consequence, not a strip classification. -/
theorem strip_slice_index_one_bijective (fixed : W →L[ℝ] Target)
    (slice : W →L[ℝ] ℝ) (orbit : W) (hnorm : slice orbit = 1)
    (horbit : fixed orbit = 0) (hfred : fixed.IsFredholm)
    (honto : Surjective fixed) (hindex : fixed.index = 1) :
    Bijective (fixed.comp slice.ker.subtypeL) := by
  have h :=
    strip_slice_index_acceptance (δ := δ) (planes := planes) (p := p)
      fixed slice orbit hnorm horbit hfred
  unfold StripIndexRealization at h
  obtain ⟨-, -, -, -, hF, hI, -⟩ := h
  have hI₀ : ContinuousLinearMap.index (𝕜 := ℝ) (E := slice.ker) (F := Target)
      (fixed.comp slice.ker.subtypeL) = 0 :=
    hI.trans (by rw [hindex]; norm_num)
  apply ContinuousLinearMap.bijective_of_surjective_of_index_eq_zero
    (𝕜 := ℝ) (E := slice.ker) (F := Target) (fixed.comp slice.ker.subtypeL)
  · exact hF.finite_ker
  · exact strip_slice_surjective (δ := δ) (planes := planes) (p := p)
      fixed slice orbit hnorm horbit honto
  · exact hI₀

/-- At full index two, the kernel in the actual normalized slice has dimension one,
provided the displayed full state operator is Fredholm and onto. -/
theorem strip_slice_index_two_finrank (fixed : W →L[ℝ] Target)
    (slice : W →L[ℝ] ℝ) (orbit : W) (hnorm : slice orbit = 1)
    (horbit : fixed orbit = 0) (hfred : fixed.IsFredholm)
    (honto : Surjective fixed) (hindex : fixed.index = 2) :
    finrank ℝ (fixed.comp slice.ker.subtypeL).ker = 1 := by
  have h :=
    strip_slice_index_acceptance (δ := δ) (planes := planes) (p := p)
      fixed slice orbit hnorm horbit hfred
  unfold StripIndexRealization at h
  obtain ⟨-, -, -, -, -, hI, -⟩ := h
  have hK := ContinuousLinearMap.index_of_surjective (𝕜 := ℝ) (E := slice.ker) (F := Target)
    (fixed.comp slice.ker.subtypeL)
    (strip_slice_surjective (δ := δ) (planes := planes) (p := p)
      fixed slice orbit hnorm horbit honto)
  rw [hI, hindex] at hK
  norm_num at hK
  exact_mod_cast hK.symm

end SlicedOperator

end JainFirst.Native.Slice.Block
