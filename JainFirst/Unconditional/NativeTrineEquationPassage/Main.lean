module

public import JainFirst.Unconditional.EquationPassage.Upgrade
public import JainFirst.Pairwise.TrineHeightSelectedProfiles
public import JainFirst.Floer.StripIndependentEnds
import all JainFirst.Floer.StripIndependentEnds

/-!
# Equation passage for the original local trine datum

The compact trine and equator branes are the published `trineArcBrane`
embeddings. Their actual supports, original target metric and physical
inclusion give the hypotheses of the existing principal-limit upgrade.
The independent-boundary small-energy theorem is applied to the constant
family of the supplied datum; its two boundary structures need not agree.

`smallEnergyGradient` supplies the exact real-source estimate consumed by
`equationPassageAt_of_smallEnergy`. In particular, it does not identify a
complex Euclidean ball with a ball for the real product norm. The resulting
`equationPassageAt` upgrades every retained locally uniform limit on the
same sequence, with the original equation and both original boundary
conditions. No endpoint, finite-energy or removable-singularity conclusion
about the limit is needed or asserted.

All statements hold for every actual `StripData trineProductForm`, hence
for the already selected `F.data aL` without a second selection or any
change of its retained exponential weight. The positive threshold here
is a local energy threshold, not that exponential weight.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeTrineEquationPassage

open JainFirst.Floer JainFirst.Pairwise.TrineAmbient
  JainFirst.Unconditional.EquationPassage
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "B" => trineArcBrane

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (B false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (B true).carrier := trineArcBrane_compactSpace true

/-- One positive local energy threshold and one gradient constant work
for all original strips of the supplied trine/equator datum. The source
balls, strip density and derivative are exactly those of
`EquationPassage.SmallEnergyGradient`. -/
theorem smallEnergyGradient (D : StripData trineProductForm) :
    ∃ eta > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      SmallEnergyGradient D globalTrine globalEquators trineSpatialInclusion eta C := by
  have hL₀ : range (B false).embedding = globalTrine := trineArcBrane_support false
  have hL₁ : range (B true).embedding = globalEquators := trineArcBrane_support true
  obtain ⟨eta, heta, C, hC, hev⟩ := exists_uniform_smallEnergy_strip_independentEnds
    ambientForm_nondegenerate (trineSpatialInclusion_isImmersion.contMDiff.of_le (by simp))
    trineSpatialInclusion_isometry.isEmbedding
    (D.freezeSmooth_tames 0) (D.freezeSmooth_tames 1)
    (trineArcBrane_lagrangian false) (trineArcBrane_lagrangian true)
    (P := fun _ ↦ D)
    (by intro _ _; simp only [StripData.freezeSmooth_endomorphism, and_self])
    (stripLower_halfChartDataConvergeWithin_const ambientForm_nondegenerate D _)
    (stripUpper_halfChartDataConvergeWithin_const ambientForm_nondegenerate D _)
  obtain ⟨p, hp⟩ := hev.exists
  refine ⟨eta, heta, C, hC, ?_⟩
  rw [← hL₀, ← hL₁]
  intro input output u z r hz hr hr4 hmass
  exact (hp input output u hz hr hr4 hmass).1

/-- Every fixed trine/equator datum has the full published principal-limit
upgrade. The threshold is chosen before the chords, sequence, finite
exceptional set and locally uniform limit. -/
theorem equationPassageAt (D : StripData trineProductForm) :
    ∃ eta > (0 : ℝ), EquationPassageAt D globalTrine globalEquators eta := by
  obtain ⟨eta, heta, C, hC, hsmall⟩ := smallEnergyGradient D
  refine ⟨eta / 2, half_pos heta, ?_⟩
  exact equationPassageAt_of_smallEnergy isSymplectic_trineProductForm
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion
    (trineArcBrane_lagrangian false) (trineArcBrane_lagrangian true)
    (trineArcBrane_support false).symm (trineArcBrane_support true).symm
    heta hC hsmall

end JainFirst.Unconditional.NativeTrineEquationPassage
