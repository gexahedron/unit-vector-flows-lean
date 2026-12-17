module

public import JainFirst.Unconditional.MovingHomotopyLevels.Lift
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff
import all JainFirst.StripCompactnessRescaling

/-! On a bounded source window with confined images, the ambient shear has
bounded derivative. The parameter is constant along each solution. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open _root_.JainFirst.Pairwise hiding closedStrip
open ContinuationHomotopySmallEnergy Floer Floer.V4 Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuation
  ContinuationCentralSmallEnergy ContinuationChordEnds ContinuationCentralEquationPassage
  CompactHomotopyEquationPassage StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM
local notation "IG" => (ModelWithCorners.prod 𝓘(ℝ, R2) I)
local notation "IP" => (ModelWithCorners.prod 𝓘(ℝ, R2) IG)
local notation "X" => (R2 × (R2 × M))
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (F → Vec3))
local notation "ι" => cobordismFixedBoundary_fullAmbientInclusion F
local notation "ιg" => Prod.map (id : R2 → R2) (cobordismFixedBoundary_fullAmbientInclusion F)
local notation "ιp" => Prod.map (id : R2 → R2) ιg
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

variable (κ : ℝ × R2 → ℝ) (hκ : ContDiff ℝ ∞ κ)

local notation "A" => (R2 × (R2 × Y))

def ambientStraight (p : A) : A :=
  (p.1,p.2.1,parameterAmbientReadback W (fun q ↦ -κ q) (p.1.1,p.2))

include hκ in
theorem ambientStraight_smooth :
    ContDiff ℝ ∞ (ambientStraight (F := F) W κ) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk
    ((parameterAmbientReadback_smooth W _ hκ.neg).comp (contDiff_fst.fst.prodMk contDiff_snd)))

theorem ambientStraight_eq (a : ℝ) (w : R2 → M) :
    ambientStraight W κ ∘ ιp ∘ lifted a 0 w = ιp ∘ straight W κ hκ a w := by
  have hi : ⇑(cobordismFixedBoundary_fullAmbientInclusion F) =
      Prod.map (Prod.map id (Prod.map ((↑) : UnitSphere → Vec3) ((↑) : UnitSphere → Vec3)))
        (sphereProductInclusion F) := by
    funext x
    simp [cobordismFixedBoundary_fullAmbientInclusion, cobordismFixedBoundary_sphereInclusion,
      cobordismFixedBoundary_sphereProductInclusion, Prod.map]
  funext z
  rw [hi]
  simp only [comp_apply,lifted,show ((0,0) : R2) = 0 from rfl,add_zero]
  rfl

theorem straight_gradient {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀))
    {w : ℕ → R2 → M} (hw : ∀ n, ContMDiffOn IR I ∞ (w n) closedStrip)
    {K : Set M} (hK : IsCompact K) (hwK : ∀ n, MapsTo (w n) closedStrip K)
    {Q : Set ℂ} (hQ : IsCompact Q) (hQS : Q ⊆ complexStrip)
    (hGrad : ∃ B, ∀ n, ∀ q ∈ L '' Q,
      ‖fderivWithin ℝ (ι ∘ w n) closedStrip q‖ ≤ B) :
    ∃ B, ∀ n, ∀ z ∈ Q, ‖fderivWithin ℝ
      (ιp ∘ straight W κ hκ (a n) (w n) ∘ L) complexStrip z‖ ≤ B := by
  have hi := (cobordismFixedBoundary_fullAmbientInclusion F).contMDiff
  obtain ⟨B,hB⟩ := lifted_gradient (hi.of_le (by simp)) a (fun _ ↦ 0) w hw hQS hGrad
  let G := fun n ↦ ιp ∘ lifted (a n) 0 (w n) ∘ L
  let J := (graphBoundaryLine 0 '' insert a₀ (range a)) ×ˢ ((L '' Q) ×ˢ (ι '' K))
  have hJ : IsCompact J :=
    (ha.isCompact_insert_range.image (continuous_id.prodMk continuous_const)).prod
      ((hQ.image Complex.equivRealProdCLM.continuous).prod (hK.image hi.continuous))
  obtain ⟨C,hC,hread⟩ := exists_uniform_embedding_readback_derivative (V := ℂ)
    ((ambientStraight_smooth W κ hκ).of_le (by simp)) hJ
  have he : ContMDiff IP 𝓘(ℝ,A) ∞ ιp :=
    (contMDiff_fst : ContMDiff IP IR ∞ (Prod.fst : X → R2)).prodMk_space
      (((contMDiff_fst : ContMDiff IG IR ∞ (Prod.fst : R2 × M → R2)).prodMk_space
        (hi.comp contMDiff_snd)).comp contMDiff_snd)
  refine ⟨C*B,fun n z hz ↦ ?_⟩
  have hz' : z ∈ complexStrip := hQS hz
  have hL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hs : ContMDiffOn IC 𝓘(ℝ,A) ∞ (G n) complexStrip :=
    he.comp_contMDiffOn ((lifted_smooth _ _ (hw n)).comp hL.contMDiffOn (fun _ h ↦ h))
  have hd := (contMDiffOn_iff_contDiffOn.1 hs).differentiableOn (by simp) z hz'
  have hg : G n z ∈ J := by
    simp only [G,comp_apply,lifted,show ((0,0) : R2) = 0 from rfl,add_zero]
    exact ⟨⟨a n,mem_insert_of_mem _ (mem_range_self n),rfl⟩,mem_image_of_mem L hz,
      mem_image_of_mem _ (hwK n (show L z ∈ closedStrip from hz'))⟩
  have h := hread (G n) complexStrip z hg (Extraction.uniqueDiffOn_complexStrip z hz') hd
  have heq : ambientStraight W κ ∘ G n = ιp ∘ straight W κ hκ (a n) (w n) ∘ L :=
    congrArg (fun f ↦ f ∘ L) (ambientStraight_eq W κ hκ (a n) (w n))
  rw [← heq]
  exact h.trans (mul_le_mul_of_nonneg_left (hB n z hz) hC)

end JainFirst.Unconditional.MovingHomotopyLevels
