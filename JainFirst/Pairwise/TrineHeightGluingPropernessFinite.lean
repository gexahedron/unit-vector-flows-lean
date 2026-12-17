module

public import JainFirst.Pairwise.TrineHeightGluingProperness
public import JainFirst.Pairwise.TrineHeightGluingFiniteFamily

/-!
# Uniform compact escape over the whole finite gluing family

For each original pair of exterior chords choose an arbitrary compact
subset of its actual native strip quotient. One later neck threshold
excludes all those sets simultaneously for every original broken pair
and every exact recovery of the retained family. The construction keeps
all original correction packets and their numerical bounds unchanged.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The actual finite-family packets escape prescribed compact subsets
of every exterior native quotient simultaneously. The same threshold
also supplies the nonstationarity of every exact recovered strip. -/
theorem TrineHeightGluingFiniteFamilyData.eventually_recovery_outside_compacts
    {D : StripData trineProductForm} {δ rate : ℝ}
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ) (hRate : 0 < rate)
    (S : ∀ input output : HamiltonianChord D globalTrine globalEquators,
      Set (StripModuli input output)) (hS : ∀ input output, IsCompact (S input output)) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ b : TrineHeightBrokenConfigurations D,
      ∀ hℓ : A.neck ≤ ℓ, ∀ g : Strip D b.1 b.2.1,
        g.map = (A.corrections b ℓ hℓ).physicalMap →
        ∃ hn : g.Nonstationary, stripPoint D b.1 b.2.1 ⟨g,hn⟩ ∉ S b.1 b.2.1 := by
  have hAway (b : TrineHeightBrokenConfigurations D) :=
    (A.branches b).inverse.eventually_recovery_outside_compact hδ hRate
      (K := A.error_constant) (ρ := A.source_radius) (hS b.1 b.2.1)
  have hNonstationary (b : TrineHeightBrokenConfigurations D) :=
    (A.branches b).inverse.eventually_recovery_nonstationary hδ hRate
      (K := A.error_constant) (ρ := A.source_radius)
  filter_upwards [eventually_all.2 hAway,eventually_all.2 hNonstationary]
    with ℓ hAwayℓ hNSℓ b hℓ g hg
  let hn := hNSℓ b (A.corrections b ℓ hℓ) g hg
  exact ⟨hn,hAwayℓ b (A.corrections b ℓ hℓ) g hg hn⟩

/-- A concrete common threshold beyond the original one gives the
finite-family compact-escape conclusion. The retained corrections are
used literally, rather than replaced by a newly selected family. -/
theorem TrineHeightGluingFiniteFamilyData.exists_neck_recovery_outside_compacts
    {D : StripData trineProductForm} {δ rate : ℝ}
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ) (hRate : 0 < rate)
    (S : ∀ input output : HamiltonianChord D globalTrine globalEquators,
      Set (StripModuli input output)) (hS : ∀ input output, IsCompact (S input output)) :
    ∃ T : ℝ, ∃ hT : A.neck ≤ T, ∀ ℓ (hℓ : T ≤ ℓ),
      ∀ b : TrineHeightBrokenConfigurations D, ∀ g : Strip D b.1 b.2.1,
        g.map = (A.corrections b ℓ (hT.trans hℓ)).physicalMap →
        ∃ hn : g.Nonstationary, stripPoint D b.1 b.2.1 ⟨g,hn⟩ ∉ S b.1 b.2.1 := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (A.eventually_recovery_outside_compacts hδ hRate S hS)
  refine ⟨max A.neck T,le_max_left _ _,?_⟩
  intro ℓ hℓ b g hg
  exact hT ℓ ((le_max_right _ _).trans hℓ) b ((le_max_left _ _).trans hℓ) g hg

end JainFirst.Pairwise.TrineAmbient
