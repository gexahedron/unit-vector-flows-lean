module

public import JainFirst.Floer.ContinuationCore
public import JainFirst.Floer.PlanarGraphContinuation
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripDomain

/-!
# The elementary planar collar attached to a native continuation strip

The boundary coordinate is obtained from the actual compactified strip map and
a smooth target projection. Its smoothness follows from the native closed-strip
regularity, including the Lagrangian side. The constructed collar meets that
literal projected boundary and has the uniform area bound proved previously.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Interval Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

/-- The actual horizontal coordinate of the lower projected strip boundary. -/
def ContinuationStrip.lowerCoordinate (u : ContinuationStrip D lower upper input output)
    (π : C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) (s : ℝ) : ℝ :=
  (π (stripMap u.map (s, 0))).1

/-- Closed-strip regularity supplies regularity along the actual Lagrangian side. -/
theorem ContinuationStrip.contDiff_lowerCoordinate
    (u : ContinuationStrip D lower upper input output)
    (π : C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯) :
    ContDiff ℝ 1 (u.lowerCoordinate π) := by
  let line (s : ℝ) : ℝ × ℝ := (s, 0)
  have hline : MapsTo line univ closedStrip := fun _ _ ↦ by simp [line]
  have hs : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ line :=
    (show ContDiff ℝ ∞ line from contDiff_id.prodMk contDiff_const).contMDiff
  have hu : ContMDiff 𝓘(ℝ) I ∞ (stripMap u.map ∘ line) :=
    contMDiffOn_univ.mp (u.smooth.comp hs.contMDiffOn hline)
  have hπ := π.contMDiff.comp hu
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) :=
    contDiff_fst.contMDiff
  exact (contMDiff_iff_contDiff.mp (hfst.comp hπ)).of_le (by simp)

/-- The actual graph condition makes the upper collar boundary equal to the
native projected strip boundary, not just to an abstract matching parameter. -/
theorem ContinuationStrip.planar_collar_upper
    (u : ContinuationStrip D lower upper input output)
    (π : C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯)
    {σ₀ σ₁ ρ : ℝ → ℝ}
    (hgraph : ∀ s, (π (stripMap u.map (s, 0))).2 =
      PlanarGraphContinuation.height σ₀ σ₁ (ρ s) (u.lowerCoordinate π s)) (s : ℝ) :
    PlanarGraphContinuation.collar σ₀ σ₁ ρ (u.lowerCoordinate π) (s, 1) =
      π (stripMap u.map (s, 0)) := by
  rw [PlanarGraphContinuation.collar_upper]
  ext
  · rfl
  · exact (hgraph s).symm

/-- The literal native boundary collar satisfies the constructed endpoint and
cutoff formula, with no supplied moving-boundary flux identity. -/
theorem ContinuationStrip.planar_collarArea_eq
    (u : ContinuationStrip D lower upper input output)
    (π : C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯)
    {σ₀ σ₁ ρ : ℝ → ℝ} (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (hρ : ContDiff ℝ 1 ρ) (a b : ℝ) :
    PlanarGraphContinuation.collarArea σ₀ σ₁ ρ (u.lowerCoordinate π) a b =
      ρ b * PlanarGraphContinuation.primitive σ₀ σ₁ (u.lowerCoordinate π b) -
        ρ a * PlanarGraphContinuation.primitive σ₀ σ₁ (u.lowerCoordinate π a) -
        PlanarGraphContinuation.correction σ₀ σ₁ ρ (u.lowerCoordinate π) a b :=
  PlanarGraphContinuation.collarArea_eq h₀ h₁ hρ (u.contDiff_lowerCoordinate π) a b

/-- One finite collar allowance applies to native continuation strips at every
neck length whenever their actual projected boundary lies in one common window. -/
theorem exists_uniform_native_planar_collar_bound
    (π : C^∞⟮I, M; 𝓘(ℝ, ℝ × ℝ), ℝ × ℝ⟯)
    {σ₀ σ₁ η : ℝ → ℝ} (h₀ : ContDiff ℝ 1 σ₀) (h₁ : ContDiff ℝ 1 σ₁)
    (hη : ContDiff ℝ 1 η) (hmono : Monotone η) (hrange : ∀ s, η s ∈ Icc (0 : ℝ) 1)
    (R : ℝ) :
    ∃ B > (0 : ℝ), ∀ T ≥ 0, ∀ {D : ContinuationData form}
      {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
      (u : ContinuationStrip D lower upper input output),
      ∀ {a b : ℝ}, a ≤ b →
      (∀ s ∈ Icc a b, u.lowerCoordinate π s ∈ Icc (-R) R) →
      |PlanarGraphContinuation.collarArea σ₀ σ₁ (PlanarGraphContinuation.roundTrip η T)
        (u.lowerCoordinate π) a b| ≤ B := by
  obtain ⟨B, hB, hbound⟩ :=
    PlanarGraphContinuation.exists_uniform_roundTrip_collar_bound h₀ h₁ hη hmono hrange R
  exact ⟨B, hB, fun T hT D lower upper input output u a b hab hwindow ↦
    hbound T hT (u.contDiff_lowerCoordinate π) hab hwindow⟩

end JainFirst.Floer
