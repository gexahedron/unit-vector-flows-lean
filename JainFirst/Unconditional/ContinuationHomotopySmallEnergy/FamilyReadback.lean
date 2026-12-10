module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.RawGraph
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.AmbientGraphReadback
import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Uniform readback of the original ambient derivative

All parameterized graphs lie in the compact image of the same parameter,
source and target carrier. The literal ambient extension of the gauge has
bounded derivative there. Its restriction reads the original physical map,
so this compares the actual within-closed-strip derivatives uniformly.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Floer.V4 _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison ContinuationCentralSmallEnergy
  Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion F
local notation "ιg" => Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F)

variable (κ : ℝ × R2 → ℝ) (hκ : ContDiff ℝ ∞ κ)

def parameterGraphCarrier (A : Set ℝ) (S : Set R2) (K : Set M) : Set (R2 × M) :=
  (fun p : ℝ × (R2 × M) ↦ (parameterGauge W κ hκ p.1).symm p.2) ''
    (A ×ˢ (S ×ˢ K))

theorem parameterGraphCarrier_isCompact {A : Set ℝ} {S : Set R2} {K : Set M}
    (hA : IsCompact A) (hS : IsCompact S) (hK : IsCompact K) :
    IsCompact (parameterGraphCarrier W κ hκ A S K) :=
  (hA.prod (hS.prod hK)).image (parameterGauge_inverse_jointSmooth W κ hκ).continuous

theorem parameterStraightenedGraph_mem_carrier {A : Set ℝ} {S : Set R2} {K : Set M}
    {a : ℝ} (ha : a ∈ A) {w : R2 → M} {z : R2} (hz : z ∈ S) (hw : w z ∈ K) :
    parameterStraightenedGraph W κ hκ a w z ∈ parameterGraphCarrier W κ hκ A S K :=
  ⟨(a,(z,w z)),⟨ha,hz,hw⟩,rfl⟩

/-- The extension is defined on the full linear ambient, not just its
embedded image. Its parameter derivative is controlled on the same carrier. -/
def parameterAmbientReadback (p : ℝ × (R2 × Y)) : Y :=
  ((cylindricalTestComplexShear W.C W.H (κ (p.1,p.2.1)) p.2.2.1.1,
    p.2.2.1.2), p.2.2.2)

include hκ in
theorem parameterAmbientReadback_smooth :
    ContDiff ℝ ∞ (parameterAmbientReadback (F := F) W κ) := by
  have hC : ContDiff ℝ ∞ (fun p : ℝ × (R2 × Y) ↦ κ (p.1,p.2.1)) :=
    hκ.comp (contDiff_fst.prodMk contDiff_snd.fst)
  have hP : ContDiff ℝ ∞ (fun p : ℝ × (R2 × Y) ↦ p.2.2.1.1) :=
    contDiff_snd.snd.fst.fst
  have h := (contDiff_cylindricalTestComplexShear W.C W.H).comp (hC.prodMk hP)
  exact (h.prodMk contDiff_snd.snd.fst.snd).prodMk contDiff_snd.snd.snd

theorem parameterAmbientReadback_recover (a : ℝ) (w : R2 → M) (z : R2) :
    parameterAmbientReadback (F := F) W κ
      (a, ιg (parameterStraightenedGraph W κ hκ a w z)) = ι (w z) := by
  have hi : ⇑(cobordismFixedBoundary_fullAmbientInclusion F) =
      Prod.map (Prod.map id (Prod.map ((↑) : UnitSphere → Vec3) ((↑) : UnitSphere → Vec3)))
        (sphereProductInclusion F) := by
    funext x
    simp [cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_sphereInclusion,
      cobordismFixedBoundary_sphereProductInclusion, Prod.map]
  have h := congrArg (cobordismFixedBoundary_fullAmbientInclusion F)
    (congrArg Prod.snd (parameterStraightenedGraph_recover W κ hκ a w z))
  rw [hi] at h ⊢
  exact h

theorem exists_uniform_parameter_readback {A : Set ℝ} {S : Set R2} {K : Set M}
    (hA : IsCompact A) (hS : IsCompact S) (hK : IsCompact K) :
    ∃ B ≥ 0, ∀ {a : ℝ}, a ∈ A → ∀ {w : R2 → M},
      ContMDiffOn Ib I 3 w closedStrip → ∀ {z : R2}, z ∈ closedStrip → z ∈ S → w z ∈ K →
      ‖fderivWithin ℝ (ι ∘ w) closedStrip z‖ ≤ B *
        ‖fderivWithin ℝ (ιg ∘ parameterStraightenedGraph W κ hκ a w) closedStrip z‖ := by
  let G := parameterGraphCarrier W κ hκ A S K
  have hG := parameterGraphCarrier_isCompact W κ hκ hA hS hK
  have hig : ContMDiff Ig 𝓘(ℝ, R2 × Y) ∞ ιg :=
    (contMDiff_fst : ContMDiff Ig Ib ∞ (Prod.fst : R2 × M → R2)).prodMk_space
      ((ι).contMDiff.comp contMDiff_snd)
  have hGY : IsCompact (A ×ˢ (ιg '' G)) := hA.prod (hG.image hig.continuous)
  obtain ⟨B,hB,hread⟩ := exists_uniform_embedding_readback_derivative (V := R2)
    ((parameterAmbientReadback_smooth (F := F) W κ hκ).of_le (by simp)) hGY
  refine ⟨B,hB,?_⟩
  intro a ha w hw z hz hzS hwK
  let v := parameterStraightenedGraph W κ hκ a w
  let g : R2 → R2 × Y := ιg ∘ v
  have hv := parameterStraightenedGraph_smooth W κ hκ a hw
  have hgSmooth : ContMDiffOn Ib 𝓘(ℝ, R2 × Y) 3 g closedStrip :=
    (hig.of_le (by norm_num)).comp_contMDiffOn hv
  have hd : DifferentiableWithinAt ℝ g closedStrip z :=
    ((contMDiffOn_iff_contDiffOn.1 hgSmooth).differentiableOn (by simp)) z hz
  have hpair := (differentiableWithinAt_const (c := a)).prodMk hd
  have hmem : (a,g z) ∈ A ×ˢ (ιg '' G) :=
    ⟨ha, v z, parameterStraightenedGraph_mem_carrier W κ hκ ha hzS hwK, rfl⟩
  have h := hread (fun q ↦ (a,g q)) closedStrip z hmem (uniqueDiffOn_closedStrip z hz) hpair
  have heq : (parameterAmbientReadback W κ ∘ fun q ↦ (a,g q)) = ι ∘ w :=
    funext (parameterAmbientReadback_recover W κ hκ a w)
  rw [heq] at h
  have hdprod : fderivWithin ℝ (fun q ↦ (a,g q)) closedStrip z =
      (0 : R2 →L[ℝ] ℝ).prod (fderivWithin ℝ g closedStrip z) := by
    rw [DifferentiableWithinAt.fderivWithin_prodMk (differentiableWithinAt_const a) hd
      (uniqueDiffOn_closedStrip z hz), fderivWithin_const_apply]
  rw [hdprod, ContinuousLinearMap.opNorm_prod, Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg _)] at h
  exact h

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
