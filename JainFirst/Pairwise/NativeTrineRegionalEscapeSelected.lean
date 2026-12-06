module

public import JainFirst.Pairwise.NativeTrineRegionalEscapeFinite
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket

/-!
# Regional compact escape on the same originally selected local datum

The original complete packet supplies finiteness of every isolated fibre.
The full original chord carrier is the prescribed four-chord carrier of
that same height datum. These proved inputs discharge the finite-carrier
premise in the regional escape theorem without a second datum, weight,
branch or correction selection.

The supplied regional family remains arbitrary. In particular these
theorems do not assert that the coherent correction producer already exists;
its literal zeros and vanishing norm estimate can be passed unchanged.
-/

public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 NativeBaseStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- On the same original selected local datum, retain the supplied
nonstationarity threshold and all quotient representatives. Full carrier
finiteness follows from that original packet, not an additional premise. -/
theorem originalLocalPacket_regionalFamily_exists_neck_quotient_outside_compacts
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : JainFirst.Analysis.HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (A : TrineRegionalFamilyData (F.data a) δ) (hδ : 0 < δ)
    (N : ℝ) (hN : A.neck ≤ N)
    (hNonstationary : ∀ b ℓ (hℓ : N ≤ ℓ),
      (A.recoveredStrip hδ b ℓ (hN.trans hℓ)).Nonstationary)
    (K : ∀ input output : HamiltonianChord (F.data a) globalTrine globalEquators,
      Set (StripModuli input output)) (hK : ∀ input output, IsCompact (K input output)) :
    ∃ T : ℝ, ∃ hT : N ≤ T, ∀ ℓ (hℓ : T ≤ ℓ),
      ∀ b : TrineHeightBrokenConfigurations (F.data a),
        A.quotient hδ b ℓ (hN.trans (hT.trans hℓ))
          (hNonstationary b ℓ (hT.trans hℓ)) ∉ K b.1 b.2.1 := by
  obtain ⟨_, _, _, _, _, _, hFinite, _⟩ := hPacket
  let : Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    trineHeightBrokenConfigurations_finite hFinite
  exact A.exists_neck_quotient_outside_compacts hδ N hN hNonstationary K hK

/-- The original selected packet and the same supplied regional zeros
give both eventual nonstationarity and compact escape past any requested
neck, with no free finiteness or native-recovery hypothesis. -/
theorem originalLocalPacket_regionalFamily_exists_neck_recoveredStrip_outside_compacts
    {ε : ℝ} (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : JainFirst.Analysis.HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (A : TrineRegionalFamilyData (F.data a) δ) (hδ : 0 < δ) (N₀ : ℝ)
    (K : ∀ input output : HamiltonianChord (F.data a) globalTrine globalEquators,
      Set (StripModuli input output)) (hK : ∀ input output, IsCompact (K input output)) :
    ∃ T : ℝ, ∃ hT : A.neck ≤ T, N₀ ≤ T ∧
      ∀ ℓ (hℓ : T ≤ ℓ), ∀ b : TrineHeightBrokenConfigurations (F.data a),
        ∃ hn : (A.recoveredStrip hδ b ℓ (hT.trans hℓ)).Nonstationary,
          A.quotient hδ b ℓ (hT.trans hℓ) hn ∉ K b.1 b.2.1 := by
  obtain ⟨_, _, _, _, _, _, hFinite, _⟩ := hPacket
  let : Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  let : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    trineHeightBrokenConfigurations_finite hFinite
  exact A.exists_neck_recoveredStrip_outside_compacts hδ N₀ K hK

end JainFirst.Pairwise.TrineAmbient
