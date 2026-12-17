module

public import JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantGauge
import all JainFirst.Native.StripAnalysis.StripComplexFrameWinding

/-!
# A native based loop from two fixed-end determinant frames

The actual continuous sections already give the four scalar phase paths.
When the two full compact end faces and their original extending frames
are constant along time, a planar gauge aligns the determinant frames.
There is no input based loop, and the same gauge cancels from the phases
of any actual boundary bases.
-/

public noncomputable section

open Bundle CategoryTheory Function Manifold Set TauCeti
open scoped unitInterval ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 100000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint

variable {X : TopCat.{0}} {κ : Type}
  (C : VectorBundleCore ℂ X (Fₘ D) κ) (L : Bool → Set X)
  (sec : Bool → ∀ x : X, (squaredDeterminantCore C).Fiber x)
  (hsec : ∀ b, Continuous (fun x ↦ (⟨x, sec b x⟩ : (squaredDeterminantCore C).TotalSpace)))
  (hn : ∀ b (p : L b), sec b p.val ≠ 0)
  (P : (b : Bool) → L b → Submodule ℝ (Fₘ D)) (hP : ∀ b p, IsComplexRealForm (P b p))
  {Ref : Submodule ℝ (Fₘ D)} (hRef : IsComplexRealForm Ref)
  (hray : ∀ b (p : L b), sec b p.val ∈ determinantSquareRay hRef (hP b p))

local notation "Line" => squaredDeterminantCore C

include hray in
/-- The actual closed signed class reads the phases in the original frames.
Every finite comparison is pointwise; continuity and closure of the circle
loop come from its geometric section construction on the glued faces. -/
theorem exists_mixedStageCobordismRelativeFramedLoop
    (u v : C(Square, X)) (hU : ∀ (b : Bool) s, u (s, edge b) ∈ L b)
    (hV : ∀ (b : Bool) s, v (s, edge b) ∈ L b)
    (hFace : ∀ (d : Bool) t, u (edge d, t) = v (edge d, t))
    (Φ Ψ : Square → (Fₘ D) ≃L[ℂ] (Fₘ D))
    (hΦ : Continuous (fun q : Square × (Fₘ D) ↦ (⟨u q.1, Φ q.1 q.2⟩ : C.TotalSpace)))
    (hΨ : Continuous (fun q : Square × (Fₘ D) ↦ (⟨v q.1, Ψ q.1 q.2⟩ : C.TotalSpace)))
    (hΦend : ∀ (d : Bool) t, Φ (edge d, t) = Φ (edge d, mid))
    (hΨend : ∀ (d : Bool) t, Ψ (edge d, t) = Ψ (edge d, mid)) :
    ∃ Γ : Path (1 : Circle) 1,
      closedLabelledThomWinding L (Line) sec hsec hn
        (closedSignedSquareDifference L false true u v (hU false) (hU true) (hV false) (hV true)
          (hFace false) (hFace true)) = Circle.degree Γ ∧
      ∀ (s : ChordInterval) (A B : Bool → (Fₘ D) ≃L[ℂ] (Fₘ D)),
        (∀ b, (Ref.map ((A b).toLinearMap.restrictScalars ℝ)).map
          ((Φ (s, edge b)).toLinearMap.restrictScalars ℝ) = P b ⟨u (s, edge b), hU b s⟩) →
        (∀ b, (Ref.map ((B b).toLinearMap.restrictScalars ℝ)).map
          ((Ψ (s, edge b)).toLinearMap.restrictScalars ℝ) = P b ⟨v (s, edge b), hV b s⟩) →
        Γ s = relativeComplexFramePhase (fun b _ ↦ A b) (fun b _ ↦ B b) s := by
  obtain ⟨Q,hQ,hDet⟩ := exists_mixedStageCobordismRelativeDeterminantGauge D Φ Ψ hΦend hΨend
  let Φ' (q : Square) : (Fₘ D) ≃L[ℂ] (Fₘ D) := (Q q.1).trans (Φ q)
  have hΦ' : Continuous (fun z : Square × (Fₘ D) ↦ (⟨u z.1, Φ' z.1 z.2⟩ : C.TotalSpace)) :=
    hΦ.comp (continuous_fst.prodMk hQ)
  let d₀ := squaredDeterminantFrame C u Φ' hΦ'
  let d₁ := squaredDeterminantFrame C v Ψ hΨ
  have hd₀ := squaredDeterminantFrameVector_ne_zero C u Φ'
  have hd₁ := squaredDeterminantFrameVector_ne_zero C v Ψ
  have hD (d : Bool) (t : ChordInterval) : d₀ (edge d, t) = d₁ (edge d, t) := by
    apply TotalSpace.ext (hFace d t)
    apply heq_of_eq
    change LinearMap.det (Φ' (edge d, t)).toLinearMap ^ 2 = LinearMap.det (Ψ (edge d, t)).toLinearMap ^ 2
    exact congrArg (· ^ (2 : ℕ)) (hDet d t)
  obtain ⟨S,T,hpS,hpT,hS₀,hS₁,hT₀,hT₁,hSL,hSR⟩ :=
    exists_labelledSquarePairMaps (Line) L sec hsec hn false true u v
      (hU false) (hU true) (hV false) (hV true) d₀ d₁ hd₀ hd₁
      (fun _ ↦ rfl) (fun _ ↦ rfl) (hD false) (hD true)
  let Γ : Path (1 : Circle) 1 :=
    framedSquareRelativeLoop (Line) S T d₀ d₁ hd₀ hd₁ hpS hpT hSL hSR (hD false) (hD true)
  refine ⟨Γ, ?_, ?_⟩
  · exact closedLabelledThomWinding_framedSquare_difference (Line) L sec hsec hn false true u v
      (hU false) (hU true) (hV false) (hV true) (hFace false) (hFace true) S T
      hpS hpT hS₀ hS₁ hT₀ hT₁ hSL hSR d₀ d₁ hd₀ hd₁
      (fun _ ↦ rfl) (fun _ ↦ rfl) (hD false) (hD true)
  · intro s A B hA hB
    let A' (d : Bool) := (A d).trans (Q s).symm
    have hu (b : Bool) : (Ref.map ((A' b).toLinearMap.restrictScalars ℝ)).map
        ((Φ' (s, edge b)).toLinearMap.restrictScalars ℝ) = P b ⟨u (s, edge b), hU b s⟩ := by
      have hh : (A' b).trans (Φ' (s, edge b)) = (A b).trans (Φ (s, edge b)) := by
        apply ContinuousLinearEquiv.ext
        funext z
        change Φ (s, edge b) (Q s ((Q s).symm (A b z))) = Φ (s, edge b) (A b z)
        rw [(Q s).apply_symm_apply]
      rw [← complexFramePlane_trans, hh, complexFramePlane_trans, hA]
    dsimp only [Γ]
    rw [framedSquareRelativeLoop_apply]
    rw [horizontalDeterminantCoefficientPhaseAt C L sec P hP hRef hray u Φ' hΦ' S hpS
        false 0 (Or.inl rfl) (hU false) hS₀ (A' false) s (hu false),
      horizontalDeterminantCoefficientPhaseAt C L sec P hP hRef hray u Φ' hΦ' S hpS
        true 1 (Or.inr rfl) (hU true) hS₁ (A' true) s (hu true),
      horizontalDeterminantCoefficientPhaseAt C L sec P hP hRef hray v Ψ hΨ T hpT
        false 0 (Or.inl rfl) (hV false) hT₀ (B false) s (hB false),
      horizontalDeterminantCoefficientPhaseAt C L sec P hP hRef hray v Ψ hΨ T hpT
        true 1 (Or.inr rfl) (hV true) hT₁ (B true) s (hB true)]
    change relativeComplexFramePhase (fun b _ ↦ A' b) (fun b _ ↦ B b) s = _
    exact mixedStageCobordismRelativePhase_axial D (fun b _ ↦ A b) (fun b _ ↦ B b)
      (fun _ ↦ (Q s).symm) s

end JainFirst.Pairwise
