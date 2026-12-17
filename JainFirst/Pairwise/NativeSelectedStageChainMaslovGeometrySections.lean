module

public import JainFirst.LabelledSquareSectionMaps

/-!
# Coherent actual sections on a finite strip chain

A square with a nonzero extending line frame and two prescribed horizontal
sections has an actual Thom-pair lift. Its vertical traces use a fixed nonzero
scalar path depending only on the two endpoint coefficients. Consequently
whole matched chord frames give whole matched section traces, including an
output face matched to an input face. No winding or index equality is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory TauCeti
open scoped unitInterval

namespace JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Square" => I × I
local notation "Q" => squareBoundaryPair

/-- The same endpoint values always select the same scalar bridge. -/
def scalarBridge (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : C(I, ℂ) :=
  Classical.choose (exists_nonzeroComplexPath a b ha hb)

private theorem scalarBridge_spec (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) :
    scalarBridge a b ha hb 0 = a ∧ scalarBridge a b ha hb 1 = b ∧
      ∀ t, scalarBridge a b ha hb t ≠ 0 :=
  Classical.choose_spec (exists_nonzeroComplexPath a b ha hb)

/-- A square extension with canonical nonzero scalar traces on both ends. -/
def scalarCompletion (a₀ a₁ : C(I, ℂ)) (h₀ : ∀ s, a₀ s ≠ 0) (h₁ : ∀ s, a₁ s ≠ 0) :
    C(Square, ℂ) :=
  squareBoundaryExtension a₀ a₁
    (scalarBridge (a₀ 0) (a₁ 0) (h₀ 0) (h₁ 0))
    (scalarBridge (a₀ 1) (a₁ 1) (h₀ 1) (h₁ 1))

private theorem scalarCompletion_bottom (a₀ a₁ : C(I, ℂ))
    (h₀ : ∀ s, a₀ s ≠ 0) (h₁ : ∀ s, a₁ s ≠ 0) (s : I) :
    scalarCompletion a₀ a₁ h₀ h₁ (s, 0) = a₀ s :=
  squareBoundaryExtension_bottom ..

private theorem scalarCompletion_top (a₀ a₁ : C(I, ℂ))
    (h₀ : ∀ s, a₀ s ≠ 0) (h₁ : ∀ s, a₁ s ≠ 0) (s : I) :
    scalarCompletion a₀ a₁ h₀ h₁ (s, 1) = a₁ s :=
  squareBoundaryExtension_top ..

private theorem scalarCompletion_end (a₀ a₁ : C(I, ℂ))
    (h₀ : ∀ s, a₀ s ≠ 0) (h₁ : ∀ s, a₁ s ≠ 0) (d : Bool) (t : I) :
    scalarCompletion a₀ a₁ h₀ h₁ (if d then 1 else 0, t) =
      scalarBridge (a₀ (if d then 1 else 0)) (a₁ (if d then 1 else 0))
        (h₀ _) (h₁ _) t := by
  cases d
  · exact squareBoundaryExtension_left _ _ _ _
      (scalarBridge_spec _ _ _ _).1.symm (scalarBridge_spec _ _ _ _).2.1.symm t
  · exact squareBoundaryExtension_right _ _ _ _
      (scalarBridge_spec _ _ _ _).1.symm (scalarBridge_spec _ _ _ _).2.1.symm t

private theorem scalarCompletion_nonzero (a₀ a₁ : C(I, ℂ))
    (h₀ : ∀ s, a₀ s ≠ 0) (h₁ : ∀ s, a₁ s ≠ 0) (q : Square)
    (hq : q ∈ unitSquareBoundary) : scalarCompletion a₀ a₁ h₀ h₁ q ≠ 0 := by
  rcases q with ⟨s,t⟩
  rcases hq with hs | hs | ht | ht
  · dsimp only at hs
    subst s
    rw [show (0 : I) = if false then 1 else 0 from rfl, scalarCompletion_end]
    exact (scalarBridge_spec _ _ _ _).2.2 t
  · dsimp only at hs
    subst s
    rw [show (1 : I) = if true then 1 else 0 from rfl, scalarCompletion_end]
    exact (scalarBridge_spec _ _ _ _).2.2 t
  · dsimp only at ht
    subst t
    rw [scalarCompletion_bottom]
    exact h₀ s
  · dsimp only at ht
    subst t
    rw [scalarCompletion_top]
    exact h₁ s

private theorem scalarCompletion_end_eq
    (a₀ a₁ b₀ b₁ : C(I, ℂ))
    (ha₀ : ∀ s, a₀ s ≠ 0) (ha₁ : ∀ s, a₁ s ≠ 0)
    (hb₀ : ∀ s, b₀ s ≠ 0) (hb₁ : ∀ s, b₁ s ≠ 0)
    (d e : Bool)
    (h₀ : a₀ (if d then 1 else 0) = b₀ (if e then 1 else 0))
    (h₁ : a₁ (if d then 1 else 0) = b₁ (if e then 1 else 0)) (t : I) :
    scalarCompletion a₀ a₁ ha₀ ha₁ (if d then 1 else 0, t) =
      scalarCompletion b₀ b₁ hb₀ hb₁ (if e then 1 else 0, t) := by
  rw [scalarCompletion_end, scalarCompletion_end]
  congr 2

variable {X : TopCat.{0}} {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)

/-- Complete prescribed actual horizontal sections using their coefficients
in the supplied extending frame. -/
def completedSquareSection
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (a₀ a₁ : C(I, C.TotalSpace))
    (ha₀ : ∀ s, (a₀ s).2 ≠ 0) (ha₁ : ∀ s, (a₁ s).2 ≠ 0)
    (hp₀ : ∀ s, (a₀ s).proj = (v (s, 0)).proj)
    (hp₁ : ∀ s, (a₁ s).proj = (v (s, 1)).proj) : C(Square, C.TotalSpace) :=
  scaledLineFrame C
    (scalarCompletion
      (lineFrameCoefficient C a₀ (horizontalLineFrame C v 0) (fun s ↦ hv (s, 0)) hp₀)
      (lineFrameCoefficient C a₁ (horizontalLineFrame C v 1) (fun s ↦ hv (s, 1)) hp₁)
      (lineFrameCoefficient_ne_zero C _ _ _ _ ha₀)
      (lineFrameCoefficient_ne_zero C _ _ _ _ ha₁)) v

theorem completedSquareSection_nonzero
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (a₀ a₁ : C(I, C.TotalSpace))
    (ha₀ : ∀ s, (a₀ s).2 ≠ 0) (ha₁ : ∀ s, (a₁ s).2 ≠ 0)
    (hp₀ : ∀ s, (a₀ s).proj = (v (s, 0)).proj)
    (hp₁ : ∀ s, (a₁ s).proj = (v (s, 1)).proj) (q : Square)
    (hq : q ∈ unitSquareBoundary) :
    (completedSquareSection C v hv a₀ a₁ ha₀ ha₁ hp₀ hp₁ q).2 ≠ 0 :=
  smul_ne_zero (scalarCompletion_nonzero _ _ _ _ q hq) (hv q)

/-- An actual map into the Thom pair, rather than a winding-valued surrogate. -/
def completedSquarePairMap
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (a₀ a₁ : C(I, C.TotalSpace))
    (ha₀ : ∀ s, (a₀ s).2 ≠ 0) (ha₁ : ∀ s, (a₁ s).2 ≠ 0)
    (hp₀ : ∀ s, (a₀ s).proj = (v (s, 0)).proj)
    (hp₁ : ∀ s, (a₁ s).proj = (v (s, 1)).proj) : Q ⟶ thomPair ℂ C.Fiber :=
  lineSquarePairMap C (completedSquareSection C v hv a₀ a₁ ha₀ ha₁ hp₀ hp₁)
    (completedSquareSection_nonzero C v hv a₀ a₁ ha₀ ha₁ hp₀ hp₁)

theorem completedSquarePairMap_proj
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (a₀ a₁ : C(I, C.TotalSpace))
    (ha₀ : ∀ s, (a₀ s).2 ≠ 0) (ha₁ : ∀ s, (a₁ s).2 ≠ 0)
    (hp₀ : ∀ s, (a₀ s).proj = (v (s, 0)).proj)
    (hp₁ : ∀ s, (a₁ s).proj = (v (s, 1)).proj) (q : Square) :
    (TopPair.Hom.fst (completedSquarePairMap C v hv a₀ a₁ ha₀ ha₁ hp₀ hp₁) q).proj =
      (v q).proj := by
  rw [completedSquarePairMap, lineSquarePairMap_fst_apply]
  rfl

theorem completedSquarePairMap_bottom
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (a₀ a₁ : C(I, C.TotalSpace))
    (ha₀ : ∀ s, (a₀ s).2 ≠ 0) (ha₁ : ∀ s, (a₁ s).2 ≠ 0)
    (hp₀ : ∀ s, (a₀ s).proj = (v (s, 0)).proj)
    (hp₁ : ∀ s, (a₁ s).proj = (v (s, 1)).proj) (s : I) :
    TopPair.Hom.fst (completedSquarePairMap C v hv a₀ a₁ ha₀ ha₁ hp₀ hp₁) (s, 0) = a₀ s := by
  rw [completedSquarePairMap, lineSquarePairMap_fst_apply]
  change (⟨(v (s, 0)).proj, scalarCompletion _ _ _ _ (s, 0) • (v (s, 0)).2⟩ : C.TotalSpace) = _
  rw [scalarCompletion_bottom]
  exact lineFrameCoefficient_smul C a₀ (horizontalLineFrame C v 0) _ hp₀ s

theorem completedSquarePairMap_top
    (v : C(Square, C.TotalSpace)) (hv : ∀ q, (v q).2 ≠ 0)
    (a₀ a₁ : C(I, C.TotalSpace))
    (ha₀ : ∀ s, (a₀ s).2 ≠ 0) (ha₁ : ∀ s, (a₁ s).2 ≠ 0)
    (hp₀ : ∀ s, (a₀ s).proj = (v (s, 0)).proj)
    (hp₁ : ∀ s, (a₁ s).proj = (v (s, 1)).proj) (s : I) :
    TopPair.Hom.fst (completedSquarePairMap C v hv a₀ a₁ ha₀ ha₁ hp₀ hp₁) (s, 1) = a₁ s := by
  rw [completedSquarePairMap, lineSquarePairMap_fst_apply]
  change (⟨(v (s, 1)).proj, scalarCompletion _ _ _ _ (s, 1) • (v (s, 1)).2⟩ : C.TotalSpace) = _
  rw [scalarCompletion_top]
  exact lineFrameCoefficient_smul C a₁ (horizontalLineFrame C v 1) _ hp₁ s

/-- Actual completed sections agree on a whole matched chord whenever the
extending frames and the prescribed two endpoint values agree there. -/
theorem completedSquarePairMap_end_eq
    (v w : C(Square, C.TotalSpace))
    (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ q, (w q).2 ≠ 0)
    (a₀ a₁ b₀ b₁ : C(I, C.TotalSpace))
    (ha₀ : ∀ s, (a₀ s).2 ≠ 0) (ha₁ : ∀ s, (a₁ s).2 ≠ 0)
    (hb₀ : ∀ s, (b₀ s).2 ≠ 0) (hb₁ : ∀ s, (b₁ s).2 ≠ 0)
    (hpa₀ : ∀ s, (a₀ s).proj = (v (s, 0)).proj)
    (hpa₁ : ∀ s, (a₁ s).proj = (v (s, 1)).proj)
    (hpb₀ : ∀ s, (b₀ s).proj = (w (s, 0)).proj)
    (hpb₁ : ∀ s, (b₁ s).proj = (w (s, 1)).proj)
    (d e : Bool) (hframe : ∀ t, v (if d then 1 else 0, t) = w (if e then 1 else 0, t))
    (h₀ : a₀ (if d then 1 else 0) = b₀ (if e then 1 else 0))
    (h₁ : a₁ (if d then 1 else 0) = b₁ (if e then 1 else 0)) (t : I) :
    TopPair.Hom.fst (completedSquarePairMap C v hv a₀ a₁ ha₀ ha₁ hpa₀ hpa₁)
        (if d then 1 else 0, t) =
      TopPair.Hom.fst (completedSquarePairMap C w hw b₀ b₁ hb₀ hb₁ hpb₀ hpb₁)
        (if e then 1 else 0, t) := by
  rw [completedSquarePairMap, completedSquarePairMap,
    lineSquarePairMap_fst_apply, lineSquarePairMap_fst_apply]
  change (⟨(v _).proj, scalarCompletion _ _ _ _ _ • (v _).2⟩ : C.TotalSpace) =
    (⟨(w _).proj, scalarCompletion _ _ _ _ _ • (w _).2⟩ : C.TotalSpace)
  have he := scalarCompletion_end_eq
    (lineFrameCoefficient C a₀ (horizontalLineFrame C v 0) (fun s ↦ hv (s, 0)) hpa₀)
    (lineFrameCoefficient C a₁ (horizontalLineFrame C v 1) (fun s ↦ hv (s, 1)) hpa₁)
    (lineFrameCoefficient C b₀ (horizontalLineFrame C w 0) (fun s ↦ hw (s, 0)) hpb₀)
    (lineFrameCoefficient C b₁ (horizontalLineFrame C w 1) (fun s ↦ hw (s, 1)) hpb₁)
    (lineFrameCoefficient_ne_zero C _ _ _ _ ha₀)
    (lineFrameCoefficient_ne_zero C _ _ _ _ ha₁)
    (lineFrameCoefficient_ne_zero C _ _ _ _ hb₀)
    (lineFrameCoefficient_ne_zero C _ _ _ _ hb₁) d e
    (congrArg₂ (fun p q : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 q.2) h₀ (hframe 0))
    (congrArg₂ (fun p q : C.TotalSpace ↦ @Div.div ℂ inferInstance p.2 q.2) h₁ (hframe 1)) t
  rw [he, hframe t]

end JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry
