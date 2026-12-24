module

public import JainFirst.Floer.BoundaryScaleCompactPrismRead
public import JainFirst.Floer.BoundaryScaleRectangleComplement
import all JainFirst.Floer.BoundaryScaleTransversePrism
import all JainFirst.RelativeEvaluationCore

/-!
# Exact original-minus-complement class of the genuine lower rectangle

The complement agrees with the seamed square outside the patch and on
its two vertical paths, and is the marked node inside. Two actual
longitudinal cuts and the transverse difference cut isolate that rectangle
in the full labelled group. This argument allows the exterior chord paths
to be nonconstant; every triangle on them cancels by literal agreement.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Convexity Metric Set TauCeti
open JainFirst.StripPrism
open scoped BigOperators

namespace JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

local notation "CI" => ChordInterval
local notation "Square" => CI × CI

variable {M : Type} [TopologicalSpace M] {L₀ L₁ : Set M}

private def stripPatchX (l b : CI) (hlb : l ≤ b) : C(ℝ,CI) :=
  ⟨fun s ↦ chordParameter (projIcc (l : ℝ) (b : ℝ) hlb s).val,
    continuous_projIcc.comp (continuous_subtype_val.comp continuous_projIcc)⟩

private theorem stripPatchX_mem (l b : CI) (hlb : l ≤ b) (s : ℝ) :
    stripPatchX l b hlb s ∈ Icc l b := by
  let x := projIcc (l : ℝ) (b : ℝ) hlb s
  have hx : x.val ∈ Icc (0 : ℝ) 1 :=
    ⟨l.property.1.trans x.property.1, x.property.2.trans b.property.2⟩
  change chordParameter x.val ∈ Icc l b
  have h : chordParameter x.val = (⟨x.val,hx⟩ : CI) := projIcc_of_mem zero_le_one hx
  rw [h]
  exact x.property

private theorem stripPatchX_identity (l b : CI) (hlb : l ≤ b) {s : ℝ} (hs : s ∈ Icc (l : ℝ) (b : ℝ)) :
    stripPatchX l b hlb s = chordParameter s := by
  change chordParameter (projIcc (l : ℝ) (b : ℝ) hlb s).val = chordParameter s
  rw [projIcc_of_mem (show (l : ℝ) ≤ (b : ℝ) from hlb) hs]

/-- The actual map of the finite patch, clamped horizontally to its original
vertical cuts. The clamping does not change any value of the patch. -/
def lowerPatchPrism (f : C(Square,M)) (l b : CI) (hlb : l ≤ b) : C(ℝ × ℝ,M) :=
  let t : C(ℝ,CI) := ⟨chordParameter, continuous_projIcc⟩
  f.comp (((stripPatchX l b hlb).comp ContinuousMap.fst).prodMk (t.comp ContinuousMap.snd))

private theorem lowerPatchPrism_apply (f : C(Square,M)) (l b : CI) (hlb : l ≤ b) (z : ℝ × ℝ) :
    lowerPatchPrism f l b hlb z = f (stripPatchX l b hlb z.1, chordParameter z.2) := rfl

private theorem chordParameter_val_of_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (chordParameter x).val = x := congrArg Subtype.val (projIcc_of_mem zero_le_one hx)

private theorem lowerPatchPrism_eq_on (f : C(Square,M)) (l b : CI) (hlb : l ≤ b)
    {z : ℝ × ℝ} (hz : z.1 ∈ Icc (l : ℝ) (b : ℝ)) :
    compactSquarePrism f z = lowerPatchPrism f l b hlb z := by
  rw [lowerPatchPrism_apply, stripPatchX_identity l b hlb hz]
  rfl

private theorem patchRectangleClass_const {L : Bool → Set M} (q : M) (hq : q ∈ L false)
    (a b c d : ℝ) :
    patchRectangleClass L false false (ContinuousMap.const (ℝ × ℝ) q) a b c d
      (fun _ ↦ hq) (fun _ ↦ hq) = 0 := by
  have hC : patchRectangleChain (ContinuousMap.const (ℝ × ℝ) q) a b c d = 0 := by
    unfold patchRectangleChain
    apply sub_eq_zero.mpr
    -- Both affine triangles are the same constant simplex, independently of the vertices.
    have h (v w : Fin (2 + 1) → ℝ × ℝ) :
        affineSimplex (ContinuousMap.const (ℝ × ℝ) q) v =
          affineSimplex (ContinuousMap.const (ℝ × ℝ) q) w :=
      ContinuousMap.ext fun _ ↦ rfl
    unfold affineChain
    exact congrArg _ (h ![(a, c), (b, c), (b, d)] ![(a, c), (a, d), (b, d)])
  have hSide : traceBoundary L false (ContinuousMap.const (ℝ × ℝ) q) c (fun _ ↦ hq) =
      traceBoundary L false (ContinuousMap.const (ℝ × ℝ) q) d (fun _ ↦ hq) :=
    ContinuousMap.ext fun _ ↦ rfl
  simp [patchRectangleClass, hC, hSide, PolygonClass.ofChains]

/-- The exact signed class difference is the actual lower patch rectangle.
This is the whole-square class on the left, not a local class assigned by
fiat. The complement is the continuous genuinely filled map, and retains
no analytical equation or limiting assumption. -/
theorem signedSquareClass_diff_eq_lowerPatchRectangle
    (f g : C(Square,M)) (hf₀ : ∀ s, f (s,0) ∈ L₀) (hf₁ : ∀ s, f (s,1) ∈ L₁)
    (hg₀ : ∀ s, g (s,0) ∈ L₀) (hg₁ : ∀ s, g (s,1) ∈ L₁)
    (l b m : CI) (hlb : l ≤ b) {q : M} (hq : q ∈ L₀)
    (hOutside : ∀ z ∈ lowerRectangleExterior l b m, g z = f z)
    (hInside : ∀ z ∈ Icc l b ×ˢ Iic m, g z = q)
    (hTop : ∀ s ∈ Icc l b, f (s,m) = q) :
    ∃ hp₀ : ∀ x, lowerPatchPrism f l b hlb (x,0) ∈ L₀,
      ∃ hp₁ : ∀ x, lowerPatchPrism f l b hlb (x,m) ∈ L₀,
      signedSquareClass (stripLabels L₀ L₁) false true f hf₀ hf₁ -
        signedSquareClass (stripLabels L₀ L₁) false true g hg₀ hg₁ =
      patchRectangleClass (stripLabels L₀ L₁) false false (lowerPatchPrism f l b hlb)
        l b 0 m hp₀ hp₁ := by
  let L := stripLabels L₀ L₁
  let F₀ := compactSquarePrism f
  let G₀ := compactSquarePrism g
  let F := lowerPatchPrism f l b hlb
  let G := lowerPatchPrism g l b hlb
  let fs := compactSquarePrismSides f hf₀ hf₁
  let gs := compactSquarePrismSides g hg₀ hg₁
  have f₀ := compactSquarePrism_bottom f hf₀ hf₁
  have f₁ := compactSquarePrism_top f hf₀ hf₁
  have g₀ := compactSquarePrism_bottom g hg₀ hg₁
  have g₁ := compactSquarePrism_top g hg₀ hg₁
  have hf₀' (x : ℝ) : F₀ (x,0) ∈ L false := (f₀ x).symm ▸ (fs false x).property
  have hf₁' (x : ℝ) : F₀ (x,1) ∈ L true := (f₁ x).symm ▸ (fs true x).property
  have hg₀' (x : ℝ) : G₀ (x,0) ∈ L false := (g₀ x).symm ▸ (gs false x).property
  have hg₁' (x : ℝ) : G₀ (x,1) ∈ L true := (g₁ x).symm ▸ (gs true x).property
  have hRF (a b : ℝ) : patchRectangleClass L false true F₀ a b 0 1 hf₀' hf₁' =
      rectangleClass L F₀ fs a b := patchRectangleClass_eq_rectangleClass L F₀ a b hf₀' hf₁' fs f₀ f₁
  have hRG (a b : ℝ) : patchRectangleClass L false true G₀ a b 0 1 hg₀' hg₁' =
      rectangleClass L G₀ gs a b := patchRectangleClass_eq_rectangleClass L G₀ a b hg₀' hg₁' gs g₀ g₁
  have hLeft : rectangleClass L F₀ fs 0 l = rectangleClass L G₀ gs 0 l := by
    rw [← hRF, ← hRG]
    refine patchRectangleClass_congr_box L false true F₀ G₀ l.property.1 zero_le_one ?_ hf₀' hf₁' hg₀' hg₁'
    intro z hz
    change f (chordParameter z.1,chordParameter z.2) = g (chordParameter z.1,chordParameter z.2)
    refine (hOutside _ (Or.inl (Or.inl ⟨?_, mem_univ _⟩))).symm
    change (chordParameter z.1).val ≤ l.val
    rw [chordParameter_val_of_mem ⟨hz.1.1, hz.1.2.trans l.property.2⟩]
    exact hz.1.2
  have hRight : rectangleClass L F₀ fs b 1 = rectangleClass L G₀ gs b 1 := by
    rw [← hRF, ← hRG]
    refine patchRectangleClass_congr_box L false true F₀ G₀ b.property.2 zero_le_one ?_ hf₀' hf₁' hg₀' hg₁'
    intro z hz
    change f (chordParameter z.1,chordParameter z.2) = g (chordParameter z.1,chordParameter z.2)
    refine (hOutside _ (Or.inl (Or.inr ⟨?_, mem_univ _⟩))).symm
    change b.val ≤ (chordParameter z.1).val
    rw [chordParameter_val_of_mem ⟨b.property.1.trans hz.1.1,hz.1.2⟩]
    exact hz.1.1
  have hFull : signedSquareClass L false true f hf₀ hf₁ - signedSquareClass L false true g hg₀ hg₁ =
      rectangleClass L F₀ fs l b - rectangleClass L G₀ gs l b := by
    rw [signedSquareClass_eq_compactPrismRectangle, signedSquareClass_eq_compactPrismRectangle]
    change rectangleClass L F₀ fs 0 1 - rectangleClass L G₀ gs 0 1 = _
    rw [rectangleClass_cut L F₀ fs f₀ f₁ 0 b 1, rectangleClass_cut L G₀ gs g₀ g₁ 0 b 1,
      rectangleClass_cut L F₀ fs f₀ f₁ 0 l b, rectangleClass_cut L G₀ gs g₀ g₁ 0 l b, hLeft, hRight]
    abel
  have hm : chordParameter m.val = m := projIcc_of_mem zero_le_one m.property
  have hp₀ (x : ℝ) : F (x,0) ∈ L₀ := by
    rw [show F (x,0) = f (stripPatchX l b hlb x,0) by simp [F, lowerPatchPrism_apply, chordParameter]]
    exact hf₀ _
  have hp₁ (x : ℝ) : F (x,m) ∈ L₀ := by
    change lowerPatchPrism f l b hlb (x,m.val) ∈ L₀
    rw [lowerPatchPrism_apply, hm, hTop _ (stripPatchX_mem l b hlb x)]
    exact hq
  have hp₂ (x : ℝ) : F (x,1) ∈ L₁ := by
    rw [show F (x,1) = f (stripPatchX l b hlb x,1) by simp [F, lowerPatchPrism_apply, chordParameter]]
    exact hf₁ _
  have hk₀ (x : ℝ) : G (x,0) ∈ L₀ := by
    rw [show G (x,0) = g (stripPatchX l b hlb x,0) by simp [G, lowerPatchPrism_apply, chordParameter]]
    exact hg₀ _
  have hk₁ (x : ℝ) : G (x,m) ∈ L₀ := by
    change lowerPatchPrism g l b hlb (x,m.val) ∈ L₀
    rw [lowerPatchPrism_apply, hm, hInside _ ⟨stripPatchX_mem l b hlb x, le_rfl⟩]
    exact hq
  have hk₂ (x : ℝ) : G (x,1) ∈ L₁ := by
    rw [show G (x,1) = g (stripPatchX l b hlb x,1) by simp [G, lowerPatchPrism_apply, chordParameter]]
    exact hg₁ _
  refine ⟨hp₀, hp₁, ?_⟩
  have hF : rectangleClass L F₀ fs l b = patchRectangleClass L false true F l b 0 1 hp₀ hp₂ := by
    rw [← hRF]
    exact patchRectangleClass_congr_box L false true F₀ F hlb zero_le_one
      (fun _ hz ↦ lowerPatchPrism_eq_on f l b hlb hz.1) hf₀' hf₁' hp₀ hp₂
  have hG : rectangleClass L G₀ gs l b = patchRectangleClass L false true G l b 0 1 hk₀ hk₂ := by
    rw [← hRG]
    exact patchRectangleClass_congr_box L false true G₀ G hlb zero_le_one
      (fun _ hz ↦ lowerPatchPrism_eq_on g l b hlb hz.1) hg₀' hg₁' hk₀ hk₂
  have hAL (t : ℝ) : F (l,t) = G (l,t) := by
    change lowerPatchPrism f l b hlb ((l : ℝ),t) = lowerPatchPrism g l b hlb ((l : ℝ),t)
    rw [lowerPatchPrism_apply, lowerPatchPrism_apply, stripPatchX_identity l b hlb (left_mem_Icc.2 hlb),
      show chordParameter l.val = l from projIcc_of_mem zero_le_one l.property]
    exact (hOutside _ (Or.inl (Or.inl ⟨le_rfl,mem_univ _⟩))).symm
  have hAR (t : ℝ) : F (b,t) = G (b,t) := by
    change lowerPatchPrism f l b hlb ((b : ℝ),t) = lowerPatchPrism g l b hlb ((b : ℝ),t)
    rw [lowerPatchPrism_apply, lowerPatchPrism_apply, stripPatchX_identity l b hlb (right_mem_Icc.2 hlb),
      show chordParameter b.val = b from projIcc_of_mem zero_le_one b.property]
    exact (hOutside _ (Or.inl (Or.inr ⟨le_rfl,mem_univ _⟩))).symm
  have hTall : patchRectangleClass L false true F l b m 1 hp₁ hp₂ =
      patchRectangleClass L false true G l b m 1 hk₁ hk₂ := by
    refine patchRectangleClass_congr_box L false true F G hlb m.property.2 ?_ hp₁ hp₂ hk₁ hk₂
    intro z hz
    change lowerPatchPrism f l b hlb z = lowerPatchPrism g l b hlb z
    rw [lowerPatchPrism_apply, lowerPatchPrism_apply]
    refine (hOutside _ (Or.inr ⟨mem_univ _, ?_⟩)).symm
    change m.val ≤ (chordParameter z.2).val
    rw [chordParameter_val_of_mem ⟨m.property.1.trans hz.2.1,hz.2.2⟩]
    exact hz.2.1
  have hLow : patchRectangleClass L false false G l b 0 m hk₀ hk₁ = 0 := by
    refine (patchRectangleClass_congr_box L false false G (ContinuousMap.const _ q) hlb m.property.1
      ?_ hk₀ hk₁ (fun _ ↦ hq) (fun _ ↦ hq)).trans
      (patchRectangleClass_const q hq l b 0 m)
    intro z hz
    change lowerPatchPrism g l b hlb z = q
    rw [lowerPatchPrism_apply]
    apply hInside
    refine ⟨stripPatchX_mem l b hlb z.1, ?_⟩
    change (chordParameter z.2).val ≤ m.val
    rw [chordParameter_val_of_mem ⟨hz.2.1,hz.2.2.trans m.property.2⟩]
    exact hz.2.2
  rw [hFull, hF, hG, patchRectangleClass_diff_transverse_cut L false false true F G l b 0 m 1
    hAL hAR hp₀ hp₁ hp₂ hk₀ hk₁ hk₂, hTall, hLow, sub_zero, sub_self, add_zero]

end JainFirst.Floer
