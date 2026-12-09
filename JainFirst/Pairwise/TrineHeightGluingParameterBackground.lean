module

public import JainFirst.Pairwise.TrineSpatialGluingParameterReadout
public import JainFirst.Pairwise.TrineHeightGluingInverse
import all JainFirst.Pairwise.TrineHeightGluingIsolatedPair
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Analysis.BoundedOpenComposition

/-!
# Neck continuity for the retained height-gluing family

The original height Hamiltonian and locally round datum supply the end
decay used to compactify the actual first jets. The resulting continuous
background retains the representatives, transports, component fields and
neck length already used by the gluing family.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => (ℝ × ℝ)
local notation "Whole" => TrineGluingWholeFeatures
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  (L : TrineHeightIsolatedGluingData q₀ δ) (R : TrineHeightIsolatedGluingData q₁ δ)

/-- Canonically extended first-jet background of the retained original
height-gluing representatives. -/
def trineHeightGluingParameterBackground (ℓ : ℝ) : Point →ᵇ Whole :=
  trineSpatialGluingParameterWholeBackground
    L.representative R.representative L.transport R.transport
    L.component.background R.component.background ℓ

/-- The native hypotheses of the height family imply supremum-norm
neck continuity without any additional parameter-regularity assumption. -/
theorem continuous_trineHeightGluingParameterBackground
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set P, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w) :
    Continuous (trineHeightGluingParameterBackground L R) := by
  obtain ⟨γ, hγ, hDecay⟩ := exists_trineHeight_uniform_nativeAsymptotics_of_locallyRound ε hε hπ
  obtain ⟨oi, ni, hi⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ input
  obtain ⟨om, nm, hm⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ middle
  obtain ⟨oo, no, ho⟩ := firstSphereHeight_fourChord_classification D ε hH hε hπ output
  let aL (out : Bool) := if out then globalArcEndPoint oo no else globalArcEndPoint om nm
  let aR (out : Bool) := if out then globalArcEndPoint om nm else globalArcEndPoint oi ni
  have hL (out : Bool) (t : ChordInterval) : (if out then output else middle).val t = aL out := by
    cases out
    · exact hm t
    · exact ho t
  have hR (out : Bool) (t : ChordInterval) : (if out then middle else input).val t = aR out := by
    cases out
    · exact hi t
    · exact hm t
  exact continuous_trineSpatialGluingParameterWholeBackground
    L.representative R.representative L.transport R.transport L.certified R.certified
    (half_pos hγ)
    (hDecay D hH hRound middle output L.representative (γ/2) (half_pos hγ) (half_lt_self hγ))
    (hDecay D hH hRound input middle R.representative (γ/2) (half_pos hγ) (half_lt_self hγ))
    aL aR hL hR L.component.background R.component.background
    L.component.background_jet R.component.background_jet

theorem trineHeightGluingParameterBackground_eq_on (ℓ : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) :
    trineHeightGluingParameterBackground L R ℓ z =
      trineSpatialGluingWholeBackground L.representative R.representative L.transport R.transport
        L.component.background R.component.background ℓ z :=
  trineSpatialGluingParameterWholeBackground_eq_on
    L.representative R.representative L.transport R.transport
    L.component.background R.component.background ℓ hz

variable (ψ : Chart) (B : Bool → Submodule ℝ Fibre)
  (I : TrineHeightGluingInverseFamily L R ψ B)

/-- The original produced compact coefficient domain also controls the
canonical parameter background on the same eventual set of necks. -/
theorem TrineHeightGluingInverseFamily.eventually_parameterBackground_domain :
    ∀ᶠ ℓ : ℝ in atTop,
      closure (range (trineHeightGluingParameterBackground L R ℓ)) ⊆ I.whole_data.compact ∧
      trineHeightGluingParameterBackground L R ℓ ∈ boundedCompositionDomain I.whole_data.domain := by
  filter_upwards [I.whole_data.background] with ℓ hℓ
  have h := trineSpatialGluingParameterWholeBackground_closure_range
    L.representative R.representative L.transport R.transport
    L.component.background R.component.background ℓ
  exact ⟨h.trans hℓ.1, h.trans hℓ.2.1⟩

end JainFirst.Pairwise.TrineAmbient
