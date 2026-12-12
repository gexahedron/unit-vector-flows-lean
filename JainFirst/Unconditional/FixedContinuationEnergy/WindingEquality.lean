module

public import JainFirst.Unconditional.FixedContinuationEnergy.MovingSection
public import JainFirst.Unconditional.FixedContinuationEnergy.RayTransport
import all JainFirst.DeterminantSquareDisk
import all JainFirst.NativeInterface.V2.Data

/-! The family of rays gives an equality on the original homology,
independently of the choices of determinant sections at both ends. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

open Bundle JainFirst.Pairwise
open scoped TauCeti.ComplexManifold

variable {D : Type} [Fintype D]
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)

variable (P : StripData (sphereProductForm D))
  (B : BraneData (sphereProductModel D) (D → UnitSphere))
  (hB : B.Valid (sphereProductForm_isSymplectic D).isNondegenerate)

open CategoryTheory
local notation "basepair" C:max => TopPair.ofSubset (X := TopCat.of Target)
  (BraneData.support C)
local notation "Zₘ" => ModuleCat.of ℤ ℤ

theorem winding_transport (A : BraneData Iₛ Target)
    (hA : A.Valid (hωD).isNondegenerate) (he : A = moving P B 1)
    (φ : basepair B ⟶ basepair A)
    (hφ : ∀ x, TopPair.Hom.fst φ x = track P (1,x)) :
    complexLineSectionWinding (braneThom B hB) =
      TopPair.singularHomologyMap φ Zₘ 2 ≫ complexLineSectionWinding (braneThom A hA) := by
  obtain ⟨s,hs,hr⟩ := moving_section P B hB
  have hn : ∀ t (p : B.support), s (t,p.val) ≠ 0 := by
    intro t p
    obtain ⟨x,hx⟩ := p.property
    rw [← hx]
    exact ne_zero_of_mem_determinantSquareRay (hr (t,x))
  have h₀ := winding_at P B hB 0 B hB (moving_zero P B).symm (𝟙 _)
    (fun x ↦ (chordFlow_self P 0 x).symm) s hs hn hr
  rw [Category.id_comp] at h₀
  rw [complexLineSectionWinding_comp, ← h₀,
    pathPair_winding (P := basepair B) (Det) (track P) s hs hn]
  exact winding_at P B hB 1 A hA he φ hφ s hs hn hr

end JainFirst.Unconditional.FixedContinuationEnergy
