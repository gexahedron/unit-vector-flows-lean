module

public import JainFirst.Pairwise.NativeTrineRegionalEscape
public import JainFirst.Pairwise.NativeTrineRegionalFamilyFinite

/-!
# Compact escape on the complete original regional family

The same supplied regional zeros avoid arbitrary compact subsets of all
original unbroken quotients after one common later neck. Finiteness is used
only for the complete original broken-pair carrier. The main consumer can
retain a previously supplied nonstationarity threshold and its proofs, so
the later restriction changes neither the selected family nor its recovery.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ : ℝ}

/-- Every exact recovery of the same supplied zeros avoids the prescribed
compact sets, uniformly over the complete original broken carrier. -/
theorem TrineRegionalFamilyData.eventually_recovery_outside_compacts
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineRegionalFamilyData D δ) (hδ : 0 ≤ δ)
    (K : ∀ input output : HamiltonianChord D globalTrine globalEquators,
      Set (StripModuli input output)) (hK : ∀ input output, IsCompact (K input output)) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ b : TrineHeightBrokenConfigurations D,
      ∀ hℓ : A.neck ≤ ℓ, ∀ g : Strip D b.1 b.2.1,
        g.map = (A.zeros b ℓ hℓ).physicalMap →
        ∀ hn : g.Nonstationary, stripPoint D b.1 b.2.1 ⟨g, hn⟩ ∉ K b.1 b.2.1 := by
  have hEach (b : TrineHeightBrokenConfigurations D) :=
    (A.branches b).inverse.eventually_regionalZero_recovery_outside_compact
      hδ A.bound_tendsto_zero (hK b.1 b.2.1)
  filter_upwards [eventually_all.2 hEach] with ℓ hAway b hℓ g hg hn
  exact hAway b (A.zeros b ℓ hℓ) (A.norm_le b ℓ hℓ) g hg hn

/-- Retain the supplied original nonstationarity threshold and quotient
representatives. One later common neck excludes every prescribed compact
set; it only restricts the same family and does not choose new zeros. -/
theorem TrineRegionalFamilyData.exists_neck_quotient_outside_compacts
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineRegionalFamilyData D δ) (hδ : 0 < δ)
    (N : ℝ) (hN : A.neck ≤ N)
    (hNonstationary : ∀ b ℓ (hℓ : N ≤ ℓ),
      (A.recoveredStrip hδ b ℓ (hN.trans hℓ)).Nonstationary)
    (K : ∀ input output : HamiltonianChord D globalTrine globalEquators,
      Set (StripModuli input output)) (hK : ∀ input output, IsCompact (K input output)) :
    ∃ T : ℝ, ∃ hT : N ≤ T, ∀ ℓ (hℓ : T ≤ ℓ),
      ∀ b : TrineHeightBrokenConfigurations D,
        A.quotient hδ b ℓ (hN.trans (hT.trans hℓ))
          (hNonstationary b ℓ (hT.trans hℓ)) ∉ K b.1 b.2.1 := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    (A.eventually_recovery_outside_compacts hδ.le K hK)
  refine ⟨max N T, le_max_left _ _, ?_⟩
  intro ℓ hℓ b
  exact hT ℓ ((le_max_right _ _).trans hℓ) b
    (hN.trans ((le_max_left _ _).trans hℓ))
    (A.recoveredStrip hδ b ℓ (hN.trans ((le_max_left _ _).trans hℓ))) rfl
    (hNonstationary b ℓ ((le_max_left _ _).trans hℓ))

/-- The same regional family supplies its own common nonstationarity
threshold, then escapes all prescribed compact sets beyond any requested
neck. No native-recovery or nonstationarity premise is added. -/
theorem TrineRegionalFamilyData.exists_neck_recoveredStrip_outside_compacts
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineRegionalFamilyData D δ) (hδ : 0 < δ) (N₀ : ℝ)
    (K : ∀ input output : HamiltonianChord D globalTrine globalEquators,
      Set (StripModuli input output)) (hK : ∀ input output, IsCompact (K input output)) :
    ∃ T : ℝ, ∃ hT : A.neck ≤ T, N₀ ≤ T ∧
      ∀ ℓ (hℓ : T ≤ ℓ), ∀ b : TrineHeightBrokenConfigurations D,
        ∃ hn : (A.recoveredStrip hδ b ℓ (hT.trans hℓ)).Nonstationary,
          A.quotient hδ b ℓ (hT.trans hℓ) hn ∉ K b.1 b.2.1 := by
  obtain ⟨N, hN, hNS⟩ := A.exists_nonstationaryNeck hδ
  obtain ⟨T, hNT, hAway⟩ :=
    A.exists_neck_quotient_outside_compacts hδ N hN hNS K hK
  refine ⟨max T N₀, hN.trans (hNT.trans (le_max_left _ _)), le_max_right _ _, ?_⟩
  intro ℓ hℓ b
  exact ⟨hNS b ℓ (hNT.trans ((le_max_left _ _).trans hℓ)),
    hAway ℓ ((le_max_left _ _).trans hℓ) b⟩

end JainFirst.Pairwise.TrineAmbient
