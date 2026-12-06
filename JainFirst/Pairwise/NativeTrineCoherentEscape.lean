module

public import JainFirst.Unconditional.TrineCoherentCorrections.Regional
public import JainFirst.Pairwise.NativeTrineRegionalEscapeSelected

/-!
# Compact escape of the same coherent local-S correction family

The coherent producer's `toRegionalFamily` is a forgetful projection: it keeps
the original branch geometry, packet, offset and the selected correction of
`C`, with the original-source envelope `(2 * C.bound * A.error_constant) *
exp (-(rate * ℓ))`. The existing regional theorems therefore apply directly.

The original selected packet supplies finiteness of the complete broken
carrier. The first theorem derives a common nonstationarity threshold. The
escape theorem retains any supplied such threshold and its nonstationarity
witnesses, and only increases the threshold for the prescribed compact sets.
No correction, packet, datum, weight, source gauge or quotient representative
is selected again. Existence of `C` still has the producer's sliced-inverse
premise; no sliced inverse is constructed here.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.TrineAmbient
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices JainFirst.Pairwise.NativeBaseStage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

namespace TrineCoherentCorrectionFamily

variable {ε δ rate : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {a : JainFirst.Analysis.HilbertParameters}
  {A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate} {hδ₀ : 0 ≤ δ}
  {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ₀}
  (C : TrineCoherentCorrectionFamily A hδ₀ Csl)

/-- One common nonstationarity threshold for the literal native recoveries of
the same coherent zeros, using finiteness from the original selected packet. -/
theorem exists_nonstationaryNeck_of_originalLocalPacket
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (hrate : 0 < rate) (hδ : 0 < δ) :
    ∃ N : ℝ, ∃ hN : C.neck ≤ N, ∀ b ℓ (hℓ : N ≤ ℓ),
      ((C.toRegionalFamily hrate).recoveredStrip hδ b ℓ (hN.trans hℓ)).Nonstationary := by
  letI : Finite (TrineHeightBrokenConfigurations (F.data a)) :=
    finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  exact (C.toRegionalFamily hrate).exists_nonstationaryNeck hδ

/-- Compact escape for the same coherent zeros, after any supplied common
nonstationarity threshold. The actual original quotient and the supplied
nonstationarity witnesses are retained for every complete broken carrier member. -/
theorem exists_neck_quotient_outside_compacts_of_originalLocalPacket
    (hε : 0 < ε) (hπ : ε < Real.pi)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (hrate : 0 < rate) (hδ : 0 < δ)
    (N : ℝ) (hN : C.neck ≤ N)
    (hNonstationary : ∀ b ℓ (hℓ : N ≤ ℓ),
      ((C.toRegionalFamily hrate).recoveredStrip hδ b ℓ (hN.trans hℓ)).Nonstationary)
    (K : ∀ input output : HamiltonianChord (F.data a) globalTrine globalEquators,
      Set (StripModuli input output))
    (hK : ∀ input output, IsCompact (K input output)) :
    ∃ T : ℝ, ∃ hT : N ≤ T, ∀ ℓ (hℓ : T ≤ ℓ),
      ∀ b : TrineHeightBrokenConfigurations (F.data a),
        (C.toRegionalFamily hrate).quotient hδ b ℓ (hN.trans (hT.trans hℓ))
          (hNonstationary b ℓ (hT.trans hℓ)) ∉ K b.1 b.2.1 :=
  originalLocalPacket_regionalFamily_exists_neck_quotient_outside_compacts
    hε hπ F a hPacket (C.toRegionalFamily hrate) hδ N hN hNonstationary K hK

end TrineCoherentCorrectionFamily

end JainFirst.Unconditional.TrineCoherentCorrections
