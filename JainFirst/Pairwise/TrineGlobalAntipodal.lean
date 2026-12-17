module

public import JainFirst.Pairwise.TrineAmbientAntipodal

/-! Antipodal anti-invariance of the final global almost complex structure
on an actual invariant open neighborhood of both clean circles. -/

@[expose] public noncomputable section

open Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace JainFirst.Pairwise.TrineAmbient

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "IS" => 𝓘(ℝ, Space)
local notation "E₃" => EuclideanSpace ℝ (Fin 2) ×
  (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

theorem circleMap_localDiffeomorph (other : Bool) :
    IsLocalDiffeomorph IS I₃ ∞ (circleMap other) := by
  cases other
  · exact ambientMap_localDiffeomorph
  · exact otherAmbientMap_localDiffeomorph

/-- The actual derivative anticommutes with the final structure wherever
both a point and its antipode lie in the prescribed model tubes. -/
theorem globalStructure_antipodal_circleMap (other : Bool) (z : ambientDomain)
    (hz : ambientMap z ∈ globalTube)
    (hAz : ambientMap (antipodalLift z) ∈ globalTube)
    (v : TangentSpace I₃ (circleMap other z)) :
    globalStructure (ambientAntipode (circleMap other z))
      (mfderiv I₃ I₃ ambientAntipode (circleMap other z) v)=
      -mfderiv I₃ I₃ ambientAntipode (circleMap other z)
        (globalStructure (circleMap other z) v) := by
  obtain ⟨w,rfl⟩ := ((circleMap_localDiffeomorph other z).isInvertible_mfderiv
    (by simp)).surjective v
  have h₀ := globalStructure_circleMap_transport other z hz w
  have h₁ := globalStructure_circleMap_transport other (antipodalLift z) hAz
    (antipodalLinear w)
  have hd := circleMap_antipodal_derivative other z w
  have hdJ := circleMap_antipodal_derivative other z (fullLinearJ w)
  calc
    _ = globalStructure (circleMap other (antipodalLift z))
        (mfderiv IS I₃ (circleMap other) (antipodalLift z) (antipodalLinear w)) :=
      congrArg₂ (fun (p : TrineProduct) (u : E₃) ↦ (show E₃ from globalStructure p u))
        (circleMap_antipodalLift other z).symm hd
    _ = mfderiv IS I₃ (circleMap other) (antipodalLift z)
        (fullLinearJ (antipodalLinear w)) := h₁
    _ = -mfderiv IS I₃ (circleMap other) (antipodalLift z)
        (antipodalLinear (fullLinearJ w)) := by
      rw [antipodalLinear_fullLinearJ,map_neg]
    _ = -mfderiv I₃ I₃ ambientAntipode (circleMap other z)
        (mfderiv IS I₃ (circleMap other) z (fullLinearJ w)) := congrArg Neg.neg hdJ.symm
    _ = _ := congrArg (fun u : E₃ ↦ -mfderiv I₃ I₃ ambientAntipode
      (circleMap other z) u) h₀.symm

/-- The first model tube lies in the actual coordinate image. -/
theorem globalTube_subset_fullTarget : (globalTube : Set TrineProduct) ⊆ fullTarget := by
  intro p hp
  exact (Classical.choose_spec (Classical.choose_spec
    exists_globalJ_near_both_cleanCircles)).2.1 (subset_closure hp)

/-- Intersecting with the antipodal inverse image makes the first tube invariant. -/
def antipodalGlobalTube : Opens TrineProduct :=
  globalTube ⊓ ⟨ambientAntipode ⁻¹' (globalTube : Set TrineProduct),
    globalTube.isOpen.preimage contMDiff_ambientAntipode.continuous⟩

@[simp] theorem antipodalGlobalTube_mem (p : TrineProduct) :
    p ∈ antipodalGlobalTube ↔ p ∈ globalTube ∧ ambientAntipode p ∈ globalTube := Iff.rfl

theorem antipodalGlobalTube_invariant (p : TrineProduct) :
    ambientAntipode p ∈ antipodalGlobalTube ↔ p ∈ antipodalGlobalTube := by
  simp only [antipodalGlobalTube_mem,ambientAntipode_twice,and_comm]

theorem antipodalLift_axisPoint (q : ℝ) :
    antipodalLift (axisPoint q)=axisPoint (q+Real.pi) := by
  apply Subtype.ext
  simp [antipodalLift_coe,axisPoint,antipodalLinear_apply]

theorem cleanCircle_subset_antipodalGlobalTube : cleanCircle ⊆ antipodalGlobalTube := by
  intro p hp
  rw [cleanCircle_eq_axis_range] at hp
  obtain ⟨q,rfl⟩ := hp
  refine ⟨axisPoint_mem_globalTube q,?_⟩
  change ambientAntipode (ambientMap (axisPoint q)) ∈ globalTube
  rw [← ambientMap_antipodalLift,antipodalLift_axisPoint]
  exact axisPoint_mem_globalTube _

/-- One invariant open set containing both clean components. -/
def antipodalModelNeighborhood : Opens TrineProduct :=
  antipodalGlobalTube ⊔ ⟨swapLast '' (antipodalGlobalTube : Set TrineProduct),
    swapLast.toHomeomorph.isOpenMap _ antipodalGlobalTube.isOpen⟩

theorem cleanCircles_subset_antipodalModelNeighborhood :
    cleanCircle ∪ otherCleanCircle ⊆ antipodalModelNeighborhood := by
  rintro p (hp|hp)
  · exact Or.inl (cleanCircle_subset_antipodalGlobalTube hp)
  · obtain ⟨x,hx,rfl⟩ := hp
    exact Or.inr ⟨x,cleanCircle_subset_antipodalGlobalTube hx,rfl⟩

theorem antipodalModelNeighborhood_invariant (p : TrineProduct) :
    ambientAntipode p ∈ antipodalModelNeighborhood ↔ p ∈ antipodalModelNeighborhood := by
  suffices hs : ∀ p : TrineProduct, p ∈ antipodalModelNeighborhood →
      ambientAntipode p ∈ antipodalModelNeighborhood by
    exact ⟨fun h ↦ by simpa only [ambientAntipode_twice] using hs _ h,hs p⟩
  intro x hx
  rcases hx with hx|⟨y,hy,rfl⟩
  · exact Or.inl ((antipodalGlobalTube_invariant x).2 hx)
  · exact Or.inr ⟨ambientAntipode y,(antipodalGlobalTube_invariant y).2 hy,rfl⟩

/-- Native derivative-level antipodal anti-invariance on the constructed neighborhood. -/
theorem globalStructure_antipodal (p : TrineProduct)
    (hp : p ∈ antipodalModelNeighborhood) (v : TangentSpace I₃ p) :
    globalStructure (ambientAntipode p) (mfderiv I₃ I₃ ambientAntipode p v)=
      -mfderiv I₃ I₃ ambientAntipode p (globalStructure p v) := by
  rcases hp with hp|⟨x,hx,rfl⟩
  · obtain ⟨z,rfl⟩ := globalTube_subset_fullTarget hp.1
    exact globalStructure_antipodal_circleMap false z hp.1
      (by rw [ambientMap_antipodalLift]; exact hp.2) v
  · obtain ⟨z,rfl⟩ := globalTube_subset_fullTarget hx.1
    exact globalStructure_antipodal_circleMap true z hx.1
      (by rw [ambientMap_antipodalLift]; exact hx.2) v

/-- The same identity for the final Floer datum, at every strip time. -/
theorem globalData_antipodal (ε t : ℝ) (p : TrineProduct)
    (hp : p ∈ antipodalModelNeighborhood) (v : TangentSpace I₃ p) :
    (globalData ε).complexStructure.tangentEndomorphism (t,ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v)=
      -mfderiv I₃ I₃ ambientAntipode p
        ((globalData ε).complexStructure.tangentEndomorphism (t,p) v) := by
  erw [globalData_structure,globalData_structure]
  exact globalStructure_antipodal p hp v

/-- The Hamiltonian in that very same datum is antipodally odd. -/
theorem globalData_hamiltonian_antipodal (ε t : ℝ) (p : TrineProduct) :
    (globalData ε).hamiltonian (t,ambientAntipode p)=
      -(globalData ε).hamiltonian (t,p) :=
  globalHamiltonian_antipodal ε p

end JainFirst.Pairwise.TrineAmbient
