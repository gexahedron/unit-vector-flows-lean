module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.Seed
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Assembly

/-!
# Audit of package FJ-seed (agent `dfj`)

Enforced three-axiom guards on every theorem of `Fredholm/Generic.lean` and `Fredholm/Seed.lean`, and `example`s:
the frozen `SeedJointFredholm` is proved with no further hypothesis, and the seed instance `DiagonalTransfer` of the
diagonal split transfer now needs only the packages S, T and the seed correspondence
(`Assembly.diagonalTransfer_of_packages`).
-/

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.family_productFrameFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.family_productFrameFredholm

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.endsJointFredholm_of_stageWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.endsJointFredholm_of_stageWindows

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.outgoing_productFrameFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.outgoing_productFrameFredholm

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.incoming_productFrameFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.incoming_productFrameFredholm

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.seedJointFredholm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm.seedJointFredholm

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm

open Function Manifold Set TauCeti
open scoped Manifold ContDiff
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalRegularity.Diagonal

noncomputable local instance fredholmAuditTraceCharted {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] :
    ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

noncomputable local instance fredholmAuditTraceManifold {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] :
    IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

/-- The frozen seed package FJ holds with no hypothesis. -/
example : SeedJointFredholm G φ edge hRef upper hUpper hR W :=
  seedJointFredholm G φ edge hRef upper hUpper hR W

/-- The seed instance of the diagonal split transfer needs only S, T and the seed correspondence. -/
example
    (hS : ∀ (s : Finset E) (k : Fin 3), SameFibreSplit (RemainingDart edge) (I₀ := nativeVertexModel V)
      (I₁ := (𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s)))
      (I₂ := nativeStageModel (endIndex edge s k).1) (N₀ := V → TrineLevel)
      (N₁ := cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
      (N₂ := NativeStageCarrier (endIndex edge s k).1))
    (hT : EndFrameTransport G φ edge hR)
    (hC : SeedCorrespondence G φ edge hRef upper hUpper hR W) :
    DiagonalTransfer G φ edge hRef upper hUpper hR W :=
  diagonalTransfer_of_packages G φ edge hRef upper hUpper hR W hS hT
    (seedJointFredholm G φ edge hRef upper hUpper hR W) hC

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Fredholm
