module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Main

/-!
# Audit of the closing theorems of the diagonal split transfer (coordinator)

Enforced three-axiom guards for the closing theorems of `Diagonal/Main.lean` and for the four package theorems they
use; `example`s showing that the general one-strip form and the seed form hold with no hypothesis, and that the member
form needs the joint Fredholm window of the members only.
-/

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.sameFibreSplit_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.sameFibreSplit_stages

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.endsDiagonalTransfer_of_fredholm_correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.endsDiagonalTransfer_of_fredholm_correspondence

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.diagonalTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.diagonalTransfer

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.memberDiagonalTransfer_of_jointFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.memberDiagonalTransfer_of_jointFredholm

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.sameFibreSplit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.sameFibreSplit

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.splitDiagonalTransfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.splitDiagonalTransfer

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.endFrameTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.endFrameTransport

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.seedJointFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.seedJointFredholm

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.seedCorrespondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.seedCorrespondence

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.memberCorrespondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.memberCorrespondence

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal

open Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Unconditional.CylindricalEndData

noncomputable local instance diagonalMainAuditTraceCharted {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

noncomputable local instance diagonalMainAuditTraceManifold {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

section Examples

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

/-- The general one-strip form at the model types of the brane carriers of every stage `s` and end `k` of the cylinder,
with no hypothesis. -/
example (s : Finset E) (k : Fin 3) :
    SplitDiagonalTransfer (RemainingDart edge) (I₀ := nativeVertexModel V)
      (I₁ := (𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s)))
      (I₂ := nativeStageModel (endIndex edge s k).1) (N₀ := V → TrineLevel)
      (N₁ := cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
      (N₂ := NativeStageCarrier (endIndex edge s k).1) :=
  Planes.splitDiagonalTransfer (RemainingDart edge)

/-- The end frame transport, with no hypothesis. -/
example : EndFrameTransport G φ edge hR := Transport.endFrameTransport G φ edge hR

/-- The transfer over the Cayley seed families, with no hypothesis. -/
example : DiagonalTransfer G φ edge hRef upper hUpper hR W :=
  diagonalTransfer G φ edge hRef upper hUpper hR W

/-- The transfer for the members of the end family needs their joint Fredholm window only. -/
example (hJ : MemberJointFredholm G φ edge hRef upper hUpper hR W) :
    MemberDiagonalTransfer G φ edge hRef upper hUpper hR W :=
  memberDiagonalTransfer_of_jointFredholm G φ edge hRef upper hUpper hR W hJ

end Examples

end JainFirst.Unconditional.CylindricalRegularity.Diagonal
