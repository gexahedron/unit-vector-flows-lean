module

public import JainFirst.Pairwise.TrineSpatialGluingNativeCurve
public import JainFirst.Pairwise.TrineHeightGluingNativeFinite
import all JainFirst.Floer.Strip

/-!
# Native real-coordinate curves for the retained finite gluing family

The before-datum interval and every original correction packet are
preserved. Whenever such a packet has an exact native recovery, the
original translation quotient has a real-coordinate neighbourhood of
that recovered strip, with a smooth lift to its native slice.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The same interval that precedes the compatible datum gives genuine
real-coordinate curves in the original native quotient. -/
theorem exists_trineHeight_family_uniform_gluingNativeCurve
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ κ > (0 : ℝ), ∀ (D : StripData trineProductForm)
      (_hH : ∀ t p, D.hamiltonian (t, p) = firstSphereHeightHamiltonian ε p)
      (_hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
        globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
          ∀ w : TangentSpace I₃ p,
            D.complexStructure.tangentEndomorphism (t, p) w = triangleProductStructure p w)
      (δ : ℝ), 0 < δ → δ < κ →
      (∀ (a b : HamiltonianChord D globalTrine globalEquators) (g : Strip D a b),
        g.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity g δ)) →
      TrineSpatialFiniteChainIndexAdditivity D δ →
      ∀ {input middle output : HamiltonianChord D globalTrine globalEquators}
        {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle}
        (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)
        (g : Strip D input output), g.Nonstationary →
        g.polygonClass = L.representative.polygonClass + R.representative.polygonClass →
        Nonempty (TrineSpatialGluingNativePhaseData g δ) ∧
          Nonempty (TrineSpatialGluingNativeCurveData g δ) := by
  obtain ⟨κ, hκ, hNative⟩ :=
    exists_trineHeight_family_uniform_gluingNativeIndexAcceptance ε hε hπ
  refine ⟨κ, hκ,
    fun D hH hRound δ hδ hδκ hRegular hAdd input middle output q₀ q₁ L R g hg hClass ↦ ?_⟩
  obtain ⟨hPhase, ⟨Q⟩⟩ := hNative D hH hRound δ hδ hδκ hRegular hAdd L R g hg hClass
  obtain ⟨A, _⟩ := Q.exists_curveData
  exact ⟨hPhase, ⟨A⟩⟩

/-- The original finite gluing family, now with local real coordinates
for every exact native recovery at every retained neck length. -/
structure TrineHeightNativeCurveGluingFiniteFamilyData (D : StripData trineProductForm)
    (δ rate : ℝ) extends TrineHeightNativeGluingFiniteFamilyData D δ rate where
  curve_recovery : ∀ b ℓ (hℓ : neck ≤ ℓ) (g : Strip D b.1 b.2.1),
    g.map = (corrections b ℓ hℓ).physicalMap →
      Nonempty (TrineSpatialGluingNativeCurveData g δ)

/-- Add the nonlinear local curve conclusions without changing the
datum, weight, neck threshold or any of the physical corrections. -/
@[expose] def TrineHeightNativeGluingFiniteFamilyData.withNativeCurves
    {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightNativeGluingFiniteFamilyData D δ rate) :
    TrineHeightNativeCurveGluingFiniteFamilyData D δ rate where
  toTrineHeightNativeGluingFiniteFamilyData := A
  curve_recovery := by
    intro b ℓ hℓ g hg
    obtain ⟨_, ⟨Q⟩, _⟩ := A.native_recovery b ℓ hℓ g hg
    obtain ⟨C, _⟩ := Q.exists_curveData
    exact ⟨C⟩

/-- The strengthened family has exactly the original native family as
its underlying data. -/
theorem TrineHeightNativeGluingFiniteFamilyData.withNativeCurves_toNative
    {D : StripData trineProductForm} {δ rate : ℝ}
    (A : TrineHeightNativeGluingFiniteFamilyData D δ rate) :
    A.withNativeCurves.toTrineHeightNativeGluingFiniteFamilyData = A := rfl

end JainFirst.Pairwise.TrineAmbient
