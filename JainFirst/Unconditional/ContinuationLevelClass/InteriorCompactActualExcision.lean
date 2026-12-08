module

public import JainFirst.Unconditional.ContinuationLevelClass.InteriorCompactPhysicalFills
public import JainFirst.Unconditional.ContinuationLevelClass.InteriorClassSurgeryFromPlateau
import all JainFirst.Unconditional.ContinuationLevelClass.SignedStripPhysicalMiddle
import all JainFirst.Floer.SignedSquareHomotopy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact surgery on the complete original labelled compactified
strip. The complementary compact square is literally unchanged
outside the chosen physical cut and the added class is the actual
capped sphere cut from the same physical radius. -/

@[expose] public noncomputable section

open CategoryTheory Complex Function Metric Set Topology TauCeti

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer StripPrism

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4600000

local notation "CI" => ChordInterval
local notation "Sq" => CI × CI

private theorem read_norm_eq_physicalRadius (x y : ℝ) {d : ℝ} (hd : 0 < d) (z : ℝ × ℝ) :
    ‖nativeCircleRead x y d z‖ = interiorPhysicalRadius x y z / d := by
  have h :
      nativeCircleRead x y d z = ((↑d:ℂ)⁻¹)*((↑(z.1-x):ℂ)+(↑(z.2-y):ℂ)*Complex.I) := by
    change ↑((z.1-x)/d) + ↑((z.2-y)/d)*Complex.I =
      ((↑d:ℂ)⁻¹)*((↑(z.1-x):ℂ)+(↑(z.2-y):ℂ)*Complex.I)
    simp only [Complex.ofReal_div]
    ring
  rw [h,norm_mul,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos hd,div_eq_mul_inv]
  exact mul_comm _ _

/-- Cut out the one honest sphere from the compactified strip; the
outside term stays on the same original side labels and full chord
paths. Its class identity is in the original integral polygon group. -/
theorem signedSquare_exists_complement_and_native_sphere_after_plateau
    {M O : Type} [TopologicalSpace M] (L : O → Set M) (lo hi : O) (f : C(Sq,M))
    (hf₀ : ∀ s, f (s,0) ∈ L lo) (hf₁ : ∀ s, f (s,1) ∈ L hi)
    {A B x y d : ℝ} (hd : 0 < d)
    (hA : A < x-d) (hB : x+d < B) (hy₀ : 2*d < y) (hy₁ : y+2*d < 1)
    (p : M) (hPlateau : ∀ z : ℝ × ℝ, z ∈ closedStrip →
      interiorPhysicalRadius x y z ∈ Icc d (2*d) → signedStripPhysicalMap f z = p) :
    ∃ g : C(Sq,M), ∃ hg₀ : ∀ s, g (s,0) ∈ L lo, ∃ hg₁ : ∀ s, g (s,1) ∈ L hi,
    ∃ sphere : C(OnePoint ℂ,M),
      sphere OnePoint.infty = p ∧ (∀ z : ℂ, 1 ≤ ‖z‖ → sphere z = p) ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 → sphere z = signedStripPhysicalMap f (nativeCircleWrite x y d z)) ∧
      (∀ s t : CI, s ≤ stripParameter A ∨ stripParameter B ≤ s → g (s,t) = f (s,t)) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip → d ≤ interiorPhysicalRadius x y z →
        signedStripPhysicalMap g z = signedStripPhysicalMap f z) ∧
      (∀ z : ℝ × ℝ, z ∈ closedStrip → interiorPhysicalRadius x y z ≤ d →
        signedStripPhysicalMap g z = p) ∧
      signedSquareClass L lo hi f hf₀ hf₁ =
        signedSquareClass L lo hi g hg₀ hg₁ +
          PolygonClass.absolute L (ContinuousMap.singularHomologyMap ℤ 2 sphere equatorRiemannSphereClass) := by
  have hRectCutLower : (0:ℝ) ≤ y-d := by linarith
  obtain ⟨g,hg₀,hg₁,hWholeExterior,hPhysicalExterior,hFilledCore⟩ :=
    exists_compactified_original_physical_interior_complement L lo hi f hf₀ hf₁
      hd hA hB hy₀ hy₁ p hPlateau
  have hPlateauR (z : ℝ × ℝ) (hz : ‖nativeCircleRead x y d z‖ ∈ Icc (1:ℝ) 2) :
      signedStripPhysicalMap f z = p := by
    have hZ : interiorPhysicalRadius x y z ∈ Icc d (2*d) := by
      rw [read_norm_eq_physicalRadius x y hd] at hz
      exact ⟨by simpa only [one_mul] using (le_div_iff₀ hd).1 hz.1,(div_le_iff₀ hd).1 hz.2⟩
    -- The clamped extensions at z.2=0,1 convention can be avoided by
    -- supplying the physical plateau on the whole positive 2*d ball.
    exact hPlateau z (by
      have hu := abs_le.1 ((abs_second_le_interiorPhysicalRadius x y z).trans hZ.2)
      constructor <;> linarith [hu.1, hu.2]) hZ
  obtain ⟨gR,sphere,hOutR,hInR,hSphere,hInf,hSExt,hgR₀,hgR₁,hClass⟩ :=
    exists_actual_interior_sphere_class_surgery_of_plateau L lo hi (signedStripPhysicalMap f)
      hd hA.le hB.le hRectCutLower (by linarith) (stripPhysicalMap_label0 L lo f hf₀)
      (stripPhysicalMap_label1 L hi f hf₁) p hPlateauR
  have hPhysicalEq (z : ℝ × ℝ) (hz : z ∈ closedStrip) :
      signedStripPhysicalMap g z = gR z := by
    have hm := read_norm_eq_physicalRadius x y hd z
    by_cases hReg : interiorPhysicalRadius x y z ≤ d
    · have h1 : ‖nativeCircleRead x y d z‖ ≤ 1 := by rw [hm]; exact (div_le_iff₀ hd).2 (by simpa only [one_mul] using hReg)
      have hpG : signedStripPhysicalMap g z = p := hFilledCore z hz hReg
      exact hpG.trans (hInR z h1).symm
    · have hHZ := le_of_not_ge hReg
      have h1 : 1 ≤ ‖nativeCircleRead x y d z‖ := by rw [hm]; exact (le_div_iff₀ hd).2 (by simpa only [one_mul] using hHZ)
      exact (hPhysicalExterior z hz hHZ).trans (hOutR z h1).symm
  have hL := signedSquareClass_diff_eq_actual_physical_middle_rectangle
    L lo hi f g hf₀ hf₁ hg₀ hg₁ A B (fun s t h ↦ (hWholeExterior s t h).symm)
  -- Read both exact complementary maps in the same finite rectangle.
  have hRect : patchRectangleClass L lo hi (signedStripPhysicalMap g) A B 0 1
      (stripPhysicalMap_label0 L lo g hg₀) (stripPhysicalMap_label1 L hi g hg₁) =
      patchRectangleClass L lo hi gR A B 0 1 hgR₀ hgR₁ := by
    let F := physicalTimeRectangleRead (signedStripPhysicalMap g) A B
    let G := physicalTimeRectangleRead gR A B
    have hEq : F = G := by
      apply ContinuousMap.ext
      rintro ⟨s,t⟩
      change signedStripPhysicalMap g (A+(B-A)*(s:ℝ),(t:ℝ)) =
        gR (A+(B-A)*(s:ℝ),(t:ℝ))
      exact hPhysicalEq _ t.property
    have hl₀ (s : CI) : F (s,0) ∈ L lo := by
      change signedStripPhysicalMap g (A+(B-A)*(s:ℝ),((0:CI):ℝ)) ∈ L lo
      simpa only [Icc.coe_zero] using
        stripPhysicalMap_label0 L lo g hg₀ (A+(B-A)*(s:ℝ))
    have hl₁ (s : CI) : F (s,1) ∈ L hi := by
      change signedStripPhysicalMap g (A+(B-A)*(s:ℝ),((1:CI):ℝ)) ∈ L hi
      simpa only [Icc.coe_one] using
        stripPhysicalMap_label1 L hi g hg₁ (A+(B-A)*(s:ℝ))
    have hr₀ (s : CI) : G (s,0) ∈ L lo := hEq ▸ hl₀ s
    have hr₁ (s : CI) : G (s,1) ∈ L hi := hEq ▸ hl₁ s
    exact (patchRectangleClass_eq_physicalTimeRectangleRead L lo hi (signedStripPhysicalMap g) A B
      (stripPhysicalMap_label0 L lo g hg₀) (stripPhysicalMap_label1 L hi g hg₁) hl₀ hl₁).trans
      ((signedSquareClass_congr L lo hi hEq hl₀ hl₁ hr₀ hr₁).trans
        (patchRectangleClass_eq_physicalTimeRectangleRead L lo hi gR A B hgR₀ hgR₁ hr₀ hr₁).symm)
  refine ⟨g,hg₀,hg₁,sphere,hInf,hSExt,hSphere,hWholeExterior,hPhysicalExterior,hFilledCore,?_⟩
  rw [hRect,hClass,add_sub_cancel_left] at hL
  exact (sub_eq_iff_eq_add.1 hL).trans (add_comm _ _)

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.signedSquare_exists_complement_and_native_sphere_after_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.signedSquare_exists_complement_and_native_sphere_after_plateau
