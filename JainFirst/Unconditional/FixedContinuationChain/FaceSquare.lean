module

public import JainFirst.Unconditional.CrossBlock.Energy.ChordSquare
import all JainFirst.DiscBoundaryWinding
import all JainFirst.SquareBoundaryWinding
import all JainFirst.FramedSquareThomWinding
import all JainFirst.SquareRelativeClass
import all JainFirst.SquareDeterminantSection
import all JainFirst.DeterminantSquareFrame
import all JainFirst.DeterminantSquareBundle
import all JainFirst.Native.SliceStationaryStrips

/-! Determinant squares on the tapered strip. The end face can move in the
complex coordinate. Its scalar path is fixed once for the whole end path.
We use the squared frame along that face to prove continuity, so the
choice of a scalar path does not require any global trivialization.
This extends CrossBlock.Energy.ChordSquare. -/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Native.StripAnalysis JainFirst.Pairwise
open JainFirst.Pairwise.TrineThomChain JainFirst.Pairwise.TrineAmbient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000

local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Core" D:max => mixedStageCobordismRelativeComplexCore D
local notation "DetCore" D:max => mixedStageCobordismRelativeDeterminantCore D
local notation "Ref" D:max => mixedStageCobordismRelativeReference D
local notation "Q" => squareBoundaryPair

attribute [local instance] complexEuclideanRealInnerProduct

variable {D : Type} [Fintype D] {L : Bool → Set (Xₘ D)} (C : MixedStageCobordismRelativeSections D L)

theorem exists_endScalar (x : I → Xₘ D) :
    ∃ p : C(I, ℂ), (∀ t, p t ≠ 0) ∧
      (C.value false (x 0) ≠ 0 → C.value true (x 1) ≠ 0 → p 0 = C.value false (x 0) ∧ p 1 = C.value true (x 1)) := by
  by_cases h : C.value false (x 0) ≠ 0 ∧ C.value true (x 1) ≠ 0
  · obtain ⟨p, h0, h1, hp⟩ := exists_nonzeroComplexPath _ _ h.1 h.2
    exact ⟨p, hp, fun _ _ ↦ ⟨h0, h1⟩⟩
  · exact ⟨ContinuousMap.const I 1, fun _ ↦ one_ne_zero, fun h₀ h₁ ↦ (h ⟨h₀, h₁⟩).elim⟩

/-- The fixed nonzero scalar path at a face, from the lower to the upper section value. -/
def endScalar (x : I → Xₘ D) : C(I, ℂ) := Classical.choose (exists_endScalar C x)

theorem endScalar_ne_zero (x : I → Xₘ D) (t : I) : endScalar C x t ≠ 0 :=
  (Classical.choose_spec (exists_endScalar C x)).1 t

theorem endScalar_ends {x : I → Xₘ D} (h₀ : C.value false (x 0) ≠ 0) (h₁ : C.value true (x 1) ≠ 0) :
    endScalar C x 0 = C.value false (x 0) ∧ endScalar C x 1 = C.value true (x 1) :=
  (Classical.choose_spec (exists_endScalar C x)).2 h₀ h₁
def endLift (x : I → Xₘ D) (t : I) : (DetCore D).TotalSpace := ⟨x t, endScalar C x t⟩

def endAngle (x : I → Xₘ D) : ℝ :=
  circlePathAngle (nonzeroDirection (endScalar C x) (endScalar_ne_zero C x))

variable (u : C(I × I, Xₘ D)) (Φ : I × I → (Fₘ D) ≃L[ℂ] (Fₘ D))
  (hΦ : Continuous fun z : (I × I) × (Fₘ D) ↦ (⟨u z.1, Φ z.1 z.2⟩ : (Core D).TotalSpace))

include hΦ in
theorem endLift_continuous (s : I) (x : I → Xₘ D) (hx : ∀ t, u (s,t) = x t)
    (hΦs : ∀ t, Φ (s,t) = Φ (s,0)) : Continuous (endLift C x) := by
  let v := squaredDeterminantFrame (Core D) u Φ hΦ
  let k := LinearMap.det ((Φ (s,0)).toLinearEquiv : (Fₘ D) →ₗ[ℂ] (Fₘ D)) ^ 2
  have hk : k ≠ 0 := squaredDeterminantFrameVector_ne_zero (Core D) u Φ (s,0)
  let a : C(I, ℂ) := ⟨fun t ↦ endScalar C x t / k,
    (endScalar C x).continuous.div_const k⟩
  let g := scaledLineFrame (DetCore D) a
    (v.comp ⟨fun t ↦ (s,t),continuous_const.prodMk continuous_id⟩)
  have he : endLift C x = ⇑g := by
    funext t
    change (⟨x t,endScalar C x t⟩ : (DetCore D).TotalSpace) =
      ⟨u (s,t),(endScalar C x t / k) •
        (LinearMap.det ((Φ (s,t)).toLinearEquiv : (Fₘ D) →ₗ[ℂ] (Fₘ D)) ^ 2)⟩
    rw [hΦs t, smul_eq_mul, div_mul_cancel₀ _ hk, hx t]
  rw [he]
  exact g.continuous

include hΦ in
theorem exists_faceSquare (hu₀ : ∀ s, u (s, 0) ∈ L false) (hu₁ : ∀ s, u (s, 1) ∈ L true)
    (x₀ x₁ : I → Xₘ D) (hx₀ : ∀ t, u (0, t) = x₀ t) (hx₁ : ∀ t, u (1, t) = x₁ t)
    (hΦ₀ : ∀ t, Φ (0,t) = Φ (0,0)) (hΦ₁ : ∀ t, Φ (1,t) = Φ (1,0)) :
    ∃ f : Q ⟶ thomPair ℂ (DetCore D).Fiber,
      (∀ q, (TopPair.Hom.fst f q).proj = u q) ∧
      (∀ s, TopPair.Hom.fst f (s, 0) =
        (⟨u (s, 0), C.value false (u (s, 0))⟩ : (DetCore D).TotalSpace)) ∧
      (∀ s, TopPair.Hom.fst f (s, 1) =
        (⟨u (s, 1), C.value true (u (s, 1))⟩ : (DetCore D).TotalSpace)) ∧
      (∀ t, TopPair.Hom.fst f (0, t) = endLift C x₀ t) ∧
      (∀ t, TopPair.Hom.fst f (1, t) = endLift C x₁ t) := by
  let v := squaredDeterminantFrame (Core D) u Φ hΦ
  have hv (q : I × I) : (v q).2 ≠ 0 := squaredDeterminantFrameVector_ne_zero (Core D) u Φ q
  let side (j : Bool) (t : I) : C(I, (DetCore D).TotalSpace) :=
    ⟨fun s ↦ ⟨u (s, t), C.value j (u (s, t))⟩,
      (C.continuous_value j).comp (u.continuous.comp (continuous_id.prodMk continuous_const))⟩
  have he₀ := endScalar_ends C (x := x₀) (C.ne_zero false ⟨x₀ 0,hx₀ 0 ▸ hu₀ 0⟩)
    (C.ne_zero true ⟨x₀ 1,hx₀ 1 ▸ hu₁ 0⟩)
  have he₁ := endScalar_ends C (x := x₁) (C.ne_zero false ⟨x₁ 0,hx₁ 0 ▸ hu₀ 1⟩)
    (C.ne_zero true ⟨x₁ 1,hx₁ 1 ▸ hu₁ 1⟩)
  let p : C(I,(DetCore D).TotalSpace) := ⟨_,endLift_continuous C u Φ hΦ 0 x₀ hx₀ hΦ₀⟩
  let q : C(I,(DetCore D).TotalSpace) := ⟨_,endLift_continuous C u Φ hΦ 1 x₁ hx₁ hΦ₁⟩
  have hbl : side false 0 0 = p 0 := by
    change (⟨u (0,0), C.value false (u (0,0))⟩ : (DetCore D).TotalSpace) = ⟨x₀ 0,endScalar C x₀ 0⟩
    rw [hx₀,he₀.1]
  have htl : side true 1 0 = p 1 := by
    change (⟨u (0,1), C.value true (u (0,1))⟩ : (DetCore D).TotalSpace) = ⟨x₀ 1,endScalar C x₀ 1⟩
    rw [hx₀,he₀.2]
  have hbr : side false 0 1 = q 0 := by
    change (⟨u (1,0), C.value false (u (1,0))⟩ : (DetCore D).TotalSpace) = ⟨x₁ 0,endScalar C x₁ 0⟩
    rw [hx₁,he₁.1]
  have htr : side true 1 1 = q 1 := by
    change (⟨u (1,1), C.value true (u (1,1))⟩ : (DetCore D).TotalSpace) = ⟨x₁ 1,endScalar C x₁ 1⟩
    rw [hx₁,he₁.2]
  obtain ⟨g, hpg, hgb, hgt, hgl, hgr, hg⟩ :=
    exists_trinePrescribedFaceLineSection (DetCore D) v hv (side false 0) (side true 1) p q
      (fun s ↦ C.ne_zero false ⟨u (s, 0), hu₀ s⟩) (fun s ↦ C.ne_zero true ⟨u (s, 1), hu₁ s⟩)
      (endScalar_ne_zero C x₀) (endScalar_ne_zero C x₁)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun t ↦ (hx₀ t).symm) (fun t ↦ (hx₁ t).symm) hbl htl hbr htr
  have hPair (q : I × I) :
      TopPair.Hom.fst (lineSquarePairMap (X := TopCat.of (Xₘ D)) (DetCore D) g hg) q = g q :=
    lineSquarePairMap_fst_apply (X := TopCat.of (Xₘ D)) (DetCore D) g hg q
  exact ⟨lineSquarePairMap (X := TopCat.of (Xₘ D)) (DetCore D) g hg,
    fun q ↦ (congrArg (fun z : (DetCore D).TotalSpace ↦ z.proj) (hPair q)).trans (hpg q),
    fun s ↦ (hPair (s, 0)).trans (hgb s), fun s ↦ (hPair (s, 1)).trans (hgt s),
    fun t ↦ (hPair (0, t)).trans (hgl t), fun t ↦ (hPair (1, t)).trans (hgr t)⟩

variable (f : Q ⟶ thomPair ℂ (DetCore D).Fiber)
  (hpf : ∀ q, (TopPair.Hom.fst f q).proj = (squaredDeterminantFrame (Core D) u Φ hΦ q).proj)

/-- On a vertical face with constant frame the coefficient phase sweeps the fixed chord-path angle. -/
theorem faceSquare_endAngle (d : Bool) (x : I → Xₘ D)
    (hΦc : ∀ t, Φ (if d then 1 else 0, t) = Φ (if d then 1 else 0, 0))
    (hf : ∀ t, TopPair.Hom.fst f (if d then 1 else 0, t) = endLift C x t) :
    circlePathAngle (framedSquareEndPhase (X := TopCat.of (Xₘ D)) (DetCore D) f (squaredDeterminantFrame (Core D) u Φ hΦ)
      (squaredDeterminantFrameVector_ne_zero (Core D) u Φ) hpf d) = endAngle C x := by
  let s₀ : I := if d then 1 else 0
  let k : ℂ := LinearMap.det ((Φ (s₀, 0)).toLinearEquiv : (Fₘ D) →ₗ[ℂ] (Fₘ D)) ^ 2
  have hk : k ≠ 0 := squaredDeterminantFrameVector_ne_zero (Core D) u Φ (s₀, 0)
  apply circlePathAngle_mul_const _ (puncturedComplexDirection (⟨k, hk⟩ : ↥({(0 : ℂ)}ᶜ : Set ℂ)))⁻¹
  intro t
  apply puncturedComplexDirection_div
  change @Div.div ℂ inferInstance (TopPair.Hom.fst f (s₀, t)).2
    (squaredDeterminantFrame (Core D) u Φ hΦ (s₀, t)).2 = endScalar C x t / k
  rw [hf t]
  change endScalar C x t /
    LinearMap.det ((Φ (s₀, t)).toLinearEquiv : (Fₘ D) →ₗ[ℂ] (Fₘ D)) ^ 2 = _
  rw [hΦc t]

/-- **Winding of a chord square**: the horizontal angle plus the two fixed chord-path angles. -/
theorem faceSquare_winding (x₀ x₁ : I → Xₘ D)
    (hΦ₀ : ∀ t, Φ (0, t) = Φ (0, 0)) (hΦ₁ : ∀ t, Φ (1, t) = Φ (1, 0))
    (hf₀ : ∀ t, TopPair.Hom.fst f (0, t) = endLift C x₀ t)
    (hf₁ : ∀ t, TopPair.Hom.fst f (1, t) = endLift C x₁ t) :
    (complexLineSectionWinding f orientedSquareRelativeClass : ℝ) * (2 * Real.pi) =
      framedSquareHorizontalAngle (X := TopCat.of (Xₘ D)) (DetCore D) f (squaredDeterminantFrame (Core D) u Φ hΦ)
        (squaredDeterminantFrameVector_ne_zero (Core D) u Φ) hpf +
        (endAngle C x₁ - endAngle C x₀) := by
  rw [complexLineSectionWinding_framedSquare_angles (X := TopCat.of (Xₘ D)) (DetCore D) f
    (squaredDeterminantFrame (Core D) u Φ hΦ) (squaredDeterminantFrameVector_ne_zero (Core D) u Φ) hpf,
    faceSquare_endAngle C u Φ hΦ f hpf true x₁ hΦ₁ hf₁,
    faceSquare_endAngle C u Φ hΦ f hpf false x₀ hΦ₀ hf₀]

end JainFirst.Unconditional.FixedContinuationChain
