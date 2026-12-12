module

public import JainFirst.Unconditional.MovingHomotopyLevels.Gap
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity
import all JainFirst.StripCompactnessRescaling

/-! The retained two-ended gap applies to the actual unpunctured limit. The complete chords are supplied by the existing slice-width argument. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, R2)

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationCentralSmallEnergy

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

set_option quotPrecheck false
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "Lend" => (fun b' : Bool ↦ Lret (if b' then chordFinish else chordStart))
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

theorem vertical (positive : Bool) :
    NativeLimitTailAnalysis Aret (Lend positive) Uret Bret
      (NativeLimitTransverseSliceCoercivity Aret) := by
  let e := cobordismFixedBoundary_fullAmbientInclusion RD
  have heIso := CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD
  have heSmooth := e.contMDiff.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hK := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hZero := retainedData_hamiltonian_zero hQ W s p b
  obtain ⟨C,hC,hVert⟩ := exists_compact_zeroH_vertical_density_bound Aret e.contMDiff hK hZero

  intro v hv hvK _ _ hEq _
  let f := EquationPassage.realRead v
  have hL : ContMDiff IR Iℂ ∞ Complex.equivRealProdCLM.symm :=
    Complex.equivRealProdCLM.symm.contDiff.contMDiff
  have hvR := hv.comp hL.contMDiffOn (fun _ (hz : _ ∈ Floer.closedStrip) ↦ hz)
  have hKR : MapsTo f Floer.closedStrip Bret := fun q hq ↦ hvK hq
  have hJ (q : R2) (hq : q ∈ Floer.openStrip) :
      mfderiv IR Iret f q (0,1) =
        (Aret).complexStructure.tangentEndomorphism (q.2,f q) (mfderiv IR Iret f q (1,0)) := by
    have hh := hEq q hq
    unfold EquationPassage.FloerEquationAt at hh
    rw [show (fun x ↦ (Aret).hamiltonian (q.2,x)) = fun _ ↦ 0 from funext (hZero q.2),
      SmoothTwoForm.hamiltonianVectorField_const,Pi.zero_apply,sub_zero] at hh
    rw [eq_neg_of_add_eq_zero_left hh,map_neg,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,neg_neg]
  exact native_zeroHamiltonian_slice_coercivity_of_vertical_bound heIso heSmooth hZero hv hC
    (fun s t ht ↦ hVert f hvR hKR hJ (s,t) ht)


theorem selected_gap (K : CylFamily) (he : edge ∉ s) :
    ∃ η > 0, ∀ χ < η, ∀ positive, LimitGap Aret (Lend positive) Uret Bret χ := by
  obtain ⟨η,hη,hGap⟩ :=
    retained_cylindrical_signed_tail_energy_gap G φ edge hQ W s p b forward K
      (retained_both_ends_tail_energy_gap hQ W s p b he)
  refine ⟨η,hη,?_⟩
  intro χ hχ positive v hv hvK h₀ h₁ hEq hInt hh hp
  have hw := native_escaping_limit_tail_width hEq hInt hh
    (vertical (forward := forward) hQ W s p b positive v hv hvK h₀ h₁ hEq hInt)
  obtain ⟨i,o,u,_,_,_,hE,_⟩ :=
    retained_cylindrical_unpunctured_limit_realization_from_data hQ W s p b K he positive
      hv hvK h₀ h₁ hEq hInt hw
  have hn := native_tail_nonstationary_of_energy_pos u (hE.symm ▸ hp)
  exact (hχ.trans_le (hGap positive i o u hn)).trans_eq hE

end JainFirst.Unconditional.MovingHomotopyLevels
