module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.Main
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Assembly

/-!
# Audit of package MC (agent `dmc`)

Enforced three-axiom guards for every theorem of `Correspondence/{Fibre,EndStrip,Main}.lean`, and `example`s showing
that the frozen `SeedCorrespondence` and `MemberCorrespondence` are proved with no further hypothesis and plug into the
compiled assemblies `diagonalTransfer_of_packages` and `memberDiagonalTransfer_of_packages`.
-/

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.chordMono_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.chordMono_val

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.stripMono_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.stripMono_map

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.stripCongr_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.stripCongr_map

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.exists_compactStrip_of_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.exists_compactStrip_of_constant

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.nonstationary_of_insertMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.nonstationary_of_insertMap

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.upperOverCrossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.upperOverCrossing

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.family_hamiltonian_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.family_hamiltonian_zero

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.family_exterior_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.family_exterior_J

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.family_productNearFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.family_productNearFibre

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.family_vertical_J' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.family_vertical_J

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.exists_fibre_correspondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.exists_fibre_correspondence

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.range_movedLowerEmbedding_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.range_movedLowerEmbedding_eq

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.exists_endStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.exists_endStrip

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.compactSupport_originalMovedLower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.compactSupport_originalMovedLower

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.endsCorrespondence_of_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.endsCorrespondence_of_flow

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.endsCorrespondence_of_hamiltonian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.endsCorrespondence_of_hamiltonian

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.seedCorrespondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.seedCorrespondence

/-- info: 'JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.memberCorrespondence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence.memberCorrespondence

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence

noncomputable section

open scoped Manifold ContDiff
open TauCeti
open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Pairwise.NativeCylindricalAdmissible
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local instance auditTraceCharted : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance auditTraceManifold : IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The frozen seed form is proved with no hypothesis. -/
example : SeedCorrespondence G φ edge hRef upper hUpper hR W :=
  seedCorrespondence G φ edge hRef upper hUpper hR W

/-- The frozen member form is proved with no hypothesis. -/
example : MemberCorrespondence G φ edge hRef upper hUpper hR W :=
  memberCorrespondence G φ edge hRef upper hUpper hR W

/-- The seed instance of the action now needs only the packages S, T and FJ-seed. -/
example
    (hS : ∀ (s : Finset E) (k : Fin 3), SameFibreSplit (RemainingDart edge) (I₀ := nativeVertexModel V)
      (I₁ := (𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s)))
      (I₂ := nativeStageModel (endIndex edge s k).1) (N₀ := V → TrineLevel)
      (N₁ := cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
      (N₂ := NativeStageCarrier (endIndex edge s k).1))
    (hT : EndFrameTransport G φ edge hR)
    (hJ : SeedJointFredholm G φ edge hRef upper hUpper hR W) :
    DiagonalTransfer G φ edge hRef upper hUpper hR W :=
  diagonalTransfer_of_packages G φ edge hRef upper hUpper hR W hS hT hJ
    (seedCorrespondence G φ edge hRef upper hUpper hR W)

/-- The member action now needs only the packages S, T and FJ-member. -/
example
    (hS : ∀ (s : Finset E) (k : Fin 3), SameFibreSplit (RemainingDart edge) (I₀ := nativeVertexModel V)
      (I₁ := (𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s)))
      (I₂ := nativeStageModel (endIndex edge s k).1) (N₀ := V → TrineLevel)
      (N₁ := cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
      (N₂ := NativeStageCarrier (endIndex edge s k).1))
    (hT : EndFrameTransport G φ edge hR)
    (hJ : MemberJointFredholm G φ edge hRef upper hUpper hR W) :
    MemberDiagonalTransfer G φ edge hRef upper hUpper hR W :=
  memberDiagonalTransfer_of_packages G φ edge hRef upper hUpper hR W hS hT hJ
    (memberCorrespondence G φ edge hRef upper hUpper hR W)

end

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Correspondence
