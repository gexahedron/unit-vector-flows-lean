module

public import JainFirst.Unconditional.FixedContinuationChain.FaceSquare
import all JainFirst.DiscBoundaryWinding
import all JainFirst.SquareBoundaryWinding
import all JainFirst.FramedSquareThomWinding
import all JainFirst.SquareRelativeClass
import all JainFirst.SquareDeterminantSection
import all JainFirst.DeterminantSquareFrame
import all JainFirst.DeterminantSquareBundle
import all JainFirst.Native.SliceStationaryStrips

/-! Compare the actual index with the winding of the lifted square. The
endpoint corrections use all of the tapered path at each end. -/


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
  (u : C(I × I, Xₘ D))

def SquareIndex (x : Bool → I → Xₘ D) (cost : Bool → ℝ) (k : ℤ) : Prop :=
  ∃ f : Q ⟶ thomPair ℂ (DetCore D).Fiber,
    (∀ q, (TopPair.Hom.fst f q).proj = u q) ∧
    (∀ s, TopPair.Hom.fst f (s, 0) =
      (⟨u (s, 0), C.value false (u (s, 0))⟩ : (DetCore D).TotalSpace)) ∧
    (∀ s, TopPair.Hom.fst f (s, 1) =
      (⟨u (s, 1), C.value true (u (s, 1))⟩ : (DetCore D).TotalSpace)) ∧
    (∀ t, TopPair.Hom.fst f (0, t) = endLift C (x false) t) ∧
    (∀ t, TopPair.Hom.fst f (1, t) = endLift C (x true) t) ∧
    (k : ℝ) * (2 * Real.pi) = (complexLineSectionWinding f orientedSquareRelativeClass : ℝ) *
      (2 * Real.pi) + cost false - cost true

theorem square_index
    (x : Bool → I → Xₘ D) (cost : Bool → ℝ) (k : ℤ)
    (hx₀ : ∀ t, u (0,t) = x false t) (hx₁ : ∀ t, u (1,t) = x true t)
    (Φ : I × I → (Fₘ D) ≃L[ℂ] (Fₘ D))
    (hΦ : Continuous fun z : (I × I) × (Fₘ D) ↦ (⟨u z.1, Φ z.1 z.2⟩ : (Core D).TotalSpace))
    (hΦ₀ : ∀ t, Φ (0,t) = Φ (0,0)) (hΦ₁ : ∀ t, Φ (1,t) = Φ (1,0))
    {n : ℕ} (a : H (n+1) ≃L[ℂ] (Fₘ D))
    (E : Bool → I → H (n + 1) ≃L[ℂ] H (n + 1))
    (hE : ∀ b, Continuous fun t ↦ (E b t : H (n + 1) →L[ℂ] H (n + 1)))
    (Pm : Bool → ℝ → Submodule ℝ (H (n + 1)))
    (hu₀ : ∀ s, u (s, 0) ∈ L false) (hu₁ : ∀ s, u (s, 1) ∈ L true)
    (hEP : ∀ b s, (realSubspace (Fin (n + 1))).map
      ((E b (stripParameter s)).toLinearEquiv.toLinearMap.restrictScalars ℝ) = Pm b s)
    (hPlane₀ : ∀ s, ((Pm false s).map (a.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((Φ (stripParameter s, 0)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        C.plane false ⟨u (stripParameter s, 0), hu₀ _⟩)
    (hPlane₁ : ∀ s, ((Pm true s).map (a.toLinearEquiv.toLinearMap.restrictScalars ℝ)).map
      ((Φ (stripParameter s, 1)).toLinearEquiv.toLinearMap.restrictScalars ℝ) =
        C.plane true ⟨u (stripParameter s, 1), hu₁ _⟩)
    (he : (k : ℝ) * (2 * Real.pi) = complexBoundaryAngle E hE + cost false - cost true) :
    SquareIndex C u x (fun d ↦ cost d + endAngle C (x d)) k := by
  obtain ⟨f,hpf,hs₀,hs₁,hl,hr⟩ := exists_faceSquare C u Φ hΦ hu₀ hu₁
    (x false) (x true) hx₀ hx₁ hΦ₀ hΦ₁
  refine ⟨f,hpf,hs₀,hs₁,hl,hr,?_⟩
  have hpv (z : I × I) : (TopPair.Hom.fst f z).proj =
      (squaredDeterminantFrame (Core D) u Φ hΦ z).proj := hpf z
  have hh := chordSquare_horizontalAngle C u Φ hΦ f hpv a E hE Pm hu₀ hu₁ hs₀ hs₁
    hEP hPlane₀ hPlane₁
  rw [faceSquare_winding C u Φ hΦ f hpv (x false) (x true) hΦ₀ hΦ₁ hl hr,hh,he]
  ring

end JainFirst.Unconditional.FixedContinuationChain
