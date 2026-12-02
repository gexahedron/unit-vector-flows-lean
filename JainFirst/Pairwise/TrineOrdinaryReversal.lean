module

public import JainFirst.Native.StripAntisymplecticPullback
public import JainFirst.Pairwise.TrineAntipodalGeometry
public import JainFirst.Pairwise.TrineGlobalAntipodal

/-!
# Antipodal reversal for ordinary trine Floer data

Any smooth compatible trine datum with the fixed balanced Hamiltonian has a
constructed transported datum and a literal energy-preserving reversal.
Global anti-invariance of the chosen almost-complex structure is unnecessary.
A prescribed invariant model region is retained by the transport.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))

/-- The actual smooth compatible antipodal transport of arbitrary trine data. -/
def ordinaryAntipodalData (D : StripData trineProductForm) : StripData trineProductForm :=
  D.antiPullback ambientAntipodeDiffeomorph ambientAntipode_antiForm

@[simp] theorem ordinaryAntipodalData_hamiltonian (D : StripData trineProductForm) :
    (ordinaryAntipodalData D).hamiltonian = D.hamiltonian := rfl

/-- All geometric premises of two-data reversal are discharged for the actual
trine constraints. Only the specified Hamiltonian is required; the compatible
almost-complex family is arbitrary. -/
def ordinaryAntipodalReversal (D : StripData trineProductForm) (ε : ℝ)
    (hH : ∀ (t : ℝ) (p : TrineProduct), D.hamiltonian (t, p) = globalHamiltonian ε p) :
    StripAntiEquivalence D (ordinaryAntipodalData D) globalTrine globalEquators :=
  D.antiPullbackReversal globalTrine globalEquators ambientAntipodeDiffeomorph
    ambientAntipode_twice ambientAntipode_globalTrine ambientAntipode_globalEquators
    ambientAntipode_antiForm (by
      intro t p
      rw [hH, hH]
      exact globalHamiltonian_antipodal ε p)

/-- The transported datum agrees with the prescribed local model on every
invariant region on which the original datum agrees with that model. -/
theorem ordinaryAntipodalData_eq_model (D : StripData trineProductForm) (ε : ℝ)
    {K : Set TrineProduct} (hK : MapsTo ambientAntipode K K)
    (hsub : K ⊆ antipodalModelNeighborhood)
    (hlocal : ∀ (t : ℝ) (p : TrineProduct), p ∈ K → ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v =
        (globalData ε).complexStructure.tangentEndomorphism (t, p) v)
    (t : ℝ) {p : TrineProduct} (hp : p ∈ K) (v : TangentSpace I₃ p) :
    (ordinaryAntipodalData D).complexStructure.tangentEndomorphism (t, p) v =
      (globalData ε).complexStructure.tangentEndomorphism (t, p) v := by
  have hanti : ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, ambientAntipodeDiffeomorph p)
        (mfderiv I₃ I₃ ambientAntipodeDiffeomorph p w) =
      -mfderiv I₃ I₃ ambientAntipodeDiffeomorph p
        (D.complexStructure.tangentEndomorphism (t, p) w) := by
    intro w
    change D.complexStructure.tangentEndomorphism (t, ambientAntipode p)
        (mfderiv I₃ I₃ ambientAntipode p w) =
      -mfderiv I₃ I₃ ambientAntipode p
        (D.complexStructure.tangentEndomorphism (t, p) w)
    rw [hlocal t (ambientAntipode p) (hK hp), hlocal t p hp]
    exact globalData_antipodal ε t p (hsub hp) w
  change (antiPullbackFamily ambientAntipodeDiffeomorph D.complexStructure).tangentEndomorphism
    (t, p) v = _
  rw [antiPullbackFamily_eq_at ambientAntipodeDiffeomorph D.complexStructure t p hanti]
  exact hlocal t p hp v

end JainFirst.Pairwise.TrineAmbient
