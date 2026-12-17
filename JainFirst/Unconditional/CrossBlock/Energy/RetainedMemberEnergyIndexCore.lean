module

public import JainFirst.Unconditional.CrossBlock.Energy.FactorReductionFinal
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback

/-!
# The chain energy–index identity on every retained cylindrical member, given the factor calibrations

Blueprint action `cross-block-bubbles--relative-chain-energy-index`; manuscript
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, §3, equation `eq:fixed-index-energy`, used for the
cross-block entries in §3.1.

An assembly of compiled theorems; no new mathematics.

* `relativeChainEnergyIndex_of_range_eq`: `RelativeChainEnergyIndex` depends on the two labels only through the
  range proofs, so a statement for every selection on one pair of labels of `j₀`, `j₁` gives it for every selection
  on any other pair of labels of the same embeddings.
* `levelIndex_eq_weightedIndex`, `relativeChainEnergyIndex_weightedIndex`: the identity in terms of the certified
  weighted sections of the source and of every level of the chain, at arbitrary weights of the window
  (`MixedStageCobordismRelativeUniformWeightCertificate.index_eq_reference`).
* `retainedData_relativeChainEnergyIndex_of_profile`: for the retained member `retainedData hQ W p s b`, its literal
  lower and upper embeddings `lowerEmbedding … hprofile`, `upperEmbedding edge hR s` and every selection, the
  identity follows from `relativeChainEnergyIndex_of_factors'` with the factor branes `movedLowerEmbedding` and
  `remainingEmbedding`, the native sections `exists_nativeSections`, the zero Hamiltonian of the member and its
  tangent transversality. The two factor calibrations and the transversality are the only hypotheses; they are
  discharged on the two original test profiles in `RetainedMemberEnergyIndex`.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8500000
set_option maxRecDepth 4096
set_option maxSynthPendingDepth 16
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 512

namespace JainFirst.Unconditional.CrossBlock

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
open JainFirst.Native.StripAnalysis

section Generic

variable (D : Type) [Fintype D]
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "planes[" j₀ "," j₁ "," m "," fr "," h₀ "," h₁ "]" =>
  cobordismFixedBoundaryTracePlanes j₀ j₁ m fr h₀ h₁

local instance retainedMemberCoreExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

/-- **Relabelling.** The energy–index identity for every selection on the labels `L₀`, `L₁` of the embeddings
`j₀`, `j₁` gives it for every selection on any other labels `L₀'`, `L₁'` of the same embeddings: both pairs of
labels are the two ranges. -/
theorem relativeChainEnergyIndex_of_range_eq {L₀ L₁ L₀' L₁' : Set (Xₘ D)}
    (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
    (hRange₀' : range j₀ = L₀') (hRange₁' : range j₁ = L₁')
    {A : StripData (nativeForm D)} {r η : ℝ}
    (h : ∀ selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η,
      RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀' hRange₁' A r η) :
    RelativeChainEnergyIndex D j₀ j₁ hRange₀' hRange₁' selection := by
  subst hRange₀ hRange₁ hRange₀' hRange₁'
  exact h selection

variable {L₀ L₁ : Set (Xₘ D)} (hRange₀ : range j₀ = L₀) (hRange₁ : range j₁ = L₁)
  {A : StripData (nativeForm D)} {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection D j₀ j₁ hRange₀ hRange₁ A r η)

/-- **The full index of an actual strip is the index of each of its certified weighted sections.** A selected
weighted section of the strip at any weight `δ`, certified against the selected zero-weight reference, has the
index `levelIndex` (`MixedStageCobordismRelativeUniformWeightCertificate.index_eq_reference`). -/
theorem levelIndex_eq_weightedIndex {δ : ℝ} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output)
    (C : CobordismFixedBoundarySpatialSectionData A (family D j₀ j₁ hRange₀ hRange₁ selection u).tube δ
      planes[j₀,j₁,u.map,(family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame,
        lower_mem_range D j₀ hRange₀ u,upper_mem_range D j₁ hRange₁ u])
    (hC : MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u
      (family D j₀ j₁ hRange₀ hRange₁ selection u).frame
      (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
      (family D j₀ j₁ hRange₀ hRange₁ selection u).reference C) :
    levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = C.linearization.index :=
  hC.index_eq_reference.symm

/-- **The energy–index identity in terms of certified weighted sections.** Under `RelativeChainEnergyIndex`, for an
actual strip `u`, a matched chain `c` with the same exterior chords, a certified weighted section `C` of `u` at a
weight `δ` and certified weighted sections `Cs i` of the levels of `c` at weights `δs i`, the energy of `u` minus
the energy of `c` is `π` times the index of `C` minus the total index of the `Cs i`. -/
theorem relativeChainEnergyIndex_weightedIndex
    (hEI : RelativeChainEnergyIndex D j₀ j₁ hRange₀ hRange₁ selection)
    {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    (c : MatchedChain A L₀ L₁ input output) {δ : ℝ}
    (C : CobordismFixedBoundarySpatialSectionData A (family D j₀ j₁ hRange₀ hRange₁ selection u).tube δ
      planes[j₀,j₁,u.map,(family D j₀ j₁ hRange₀ hRange₁ selection u).frame.frame,
        lower_mem_range D j₀ hRange₀ u,upper_mem_range D j₁ hRange₁ u])
    (hC : MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ u
      (family D j₀ j₁ hRange₀ hRange₁ selection u).frame
      (lower_mem_range D j₀ hRange₀ u) (upper_mem_range D j₁ hRange₁ u)
      (family D j₀ j₁ hRange₀ hRange₁ selection u).reference C)
    (δs : Fin (c.length + 1) → ℝ)
    (Cs : ∀ i, CobordismFixedBoundarySpatialSectionData A
      (family D j₀ j₁ hRange₀ hRange₁ selection (c.level i)).tube (δs i)
      planes[j₀,j₁,(c.level i).map,(family D j₀ j₁ hRange₀ hRange₁ selection (c.level i)).frame.frame,
        lower_mem_range D j₀ hRange₀ (c.level i),upper_mem_range D j₁ hRange₁ (c.level i)])
    (hCs : ∀ i, MixedStageCobordismRelativeUniformWeightCertificate D j₀ j₁ (c.level i)
      (family D j₀ j₁ hRange₀ hRange₁ selection (c.level i)).frame
      (lower_mem_range D j₀ hRange₀ (c.level i)) (upper_mem_range D j₁ hRange₁ (c.level i))
      (family D j₀ j₁ hRange₀ hRange₁ selection (c.level i)).reference (Cs i)) :
    u.energy - c.energy = Real.pi *
      ((C.linearization.index - ∑ i, (Cs i).linearization.index : ℤ) : ℝ) := by
  have hu : levelIndex D j₀ j₁ hRange₀ hRange₁ selection u = C.linearization.index :=
    levelIndex_eq_weightedIndex D j₀ j₁ hRange₀ hRange₁ selection u C hC
  have hc : chainIndex D j₀ j₁ hRange₀ hRange₁ selection c = ∑ i, (Cs i).linearization.index := by
    unfold chainIndex
    exact Finset.sum_congr rfl fun i _ ↦
      levelIndex_eq_weightedIndex D j₀ j₁ hRange₀ hRange₁ selection (c.level i) (Cs i) (hCs i)
  have h := hEI u c
  rw [hu, hc] at h
  exact h

end Generic

end JainFirst.Unconditional.CrossBlock

namespace JainFirst.Unconditional.CrossBlock.RetainedMember

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.NativeInterface.V2 JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalReindex JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CrossBlock

section Factors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "hPair" => (isSymplectic_sphereAreaForm.isNondegenerate.prod
  isSymplectic_sphereAreaForm.isNondegenerate)

/-- The bundled moved lower factor is a Lagrangian map for the regrouped product form
(`movedLowerParam_isLagrangian`). -/
theorem movedLowerEmbedding_isLagrangianMap (P : StripData (sphereProductForm (Dart E))) :
    ((hPair).prod (sphereProductForm_isSymplectic RD).isNondegenerate).IsLagrangianMap IV
      (movedLowerEmbedding G φ edge P :
        (V → TrineLevel) → (UnitSphere × UnitSphere) × (RD → UnitSphere)) := by
  have he : (movedLowerEmbedding G φ edge P :
      (V → TrineLevel) → (UnitSphere × UnitSphere) × (RD → UnitSphere)) =
      movedLowerParam G φ edge P := funext (movedLowerEmbedding_apply G φ edge P)
  rw [he]
  exact (movedLowerParam_isLagrangian G φ edge P).isLagrangianMap

/-- The bundled remaining factor is a Lagrangian map for the remaining sphere form
(`remainingParam_isLagrangian`). -/
theorem remainingEmbedding_isLagrangianMap (s : Finset E) :
    (sphereProductForm_isSymplectic RD).isNondegenerate.IsLagrangianMap
      (nativeStageModel (remainingActive edge s))
      (remainingEmbedding edge s : NativeStageCarrier (remainingActive edge s) → RD → UnitSphere) := by
  have he : (remainingEmbedding edge s : NativeStageCarrier (remainingActive edge s) → RD → UnitSphere) =
      remainingParam edge s := funext (remainingEmbedding_apply edge s)
  rw [he]
  exact (remainingParam_isLagrangian edge s).isLagrangianMap

end Factors

section Retained

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
  (sphereProductModel RD))
local notation "P" => originalHeightData hRef upper hUpper a
local notation "A" => retainedData hQ W p s b

local instance retainedMemberCoreExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance retainedMemberCoreTraceChart : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))
local instance retainedMemberCoreTraceManifold : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- **The chain energy–index identity on the retained member `retainedData hQ W p s b`, for any smooth test
profile.** For the literal lower and upper embeddings of the member and EVERY selection of its section families,
`RelativeChainEnergyIndex` holds, given the two factor calibrations on the original factor branes
`movedLowerEmbedding G φ edge (P (∅, false))` and `remainingEmbedding edge s` and the tangent transversality of
the two literal embeddings. The native sections, the closed nonempty factor ranges, the Lagrangian conditions and
the zero Hamiltonian are those of the member; no selection is made. -/
theorem retainedData_relativeChainEnergyIndex_of_profile
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (hFactorP : LowerFactorMaslovArea RD (movedLowerEmbedding G φ edge (P (∅, false)))
      (movedLowerEmbedding_isLagrangianMap G φ edge (P (∅, false))))
    (hFactorQ : RestFactorMaslovArea RD (remainingEmbedding edge s)
      (remainingEmbedding_isLagrangianMap edge s))
    (hTrans : ∀ (x : ℝ × (V → TrineLevel))
      (y : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s)),
      lowerEmbedding G φ edge (P (∅, false)) hprofile x = upperEmbedding edge hR s y →
      IsCompl (mfderiv (𝓘(ℝ).prod IV) IA
        (lowerEmbedding G φ edge (P (∅, false)) hprofile) x).range
        (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
          (upperEmbedding edge hR s) y).range)
    {r η : ℝ}
    (selection : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) A r η) :
    RelativeChainEnergyIndex RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) selection := by
  obtain ⟨C, hC₀, hC₁⟩ := exists_nativeSections G φ edge hR (P (∅, false)) hprofile s
  have hj₀ : range (lowerEmbedding G φ edge (P (∅, false)) hprofile) =
      cobordismFixedBoundaryLower profile (range (movedLowerEmbedding G φ edge (P (∅, false)))) :=
    cobordismFixedBoundaryLowerEmbedding_range hprofile (movedLowerEmbedding G φ edge (P (∅, false)))
  have hj₁ : range (upperEmbedding edge hR s) =
      cobordismFixedBoundaryUpper hR (range (remainingEmbedding edge s)) :=
    cobordismFixedBoundaryUpperEmbedding_range hR (remainingEmbedding edge s)
  have key : ∀ sel : MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s) hj₀ hj₁ A r η,
      RelativeChainEnergyIndex RD (lowerEmbedding G φ edge (P (∅, false)) hprofile)
        (upperEmbedding edge hR s) hj₀ hj₁ sel := by
    intro sel
    exact relativeChainEnergyIndex_of_factors' RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      hR (Fact.out (p := R < 1 / 8)) hprofile
      (movedLowerEmbedding G φ edge (P (∅, false)))
      (movedLowerEmbedding_range_isClosed G φ edge (P (∅, false)))
      (movedLowerEmbedding_isLagrangianMap G φ edge (P (∅, false)))
      (remainingEmbedding edge s) (remainingEmbedding_range_isClosed edge s)
      (remainingEmbedding_isLagrangianMap edge s) (remainingEmbedding_range_nonempty edge s)
      hj₀ hj₁ C hC₀ hC₁ (retainedData_hamiltonian_zero hQ W s p b)
      (lowerEmbedding_isLagrangian G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_isLagrangian edge hR s)
      (fun _ x y hx hy ↦ hTrans x y (hx.trans hy.symm)) hFactorP hFactorQ sel
  intro input output u c
  exact relativeChainEnergyIndex_of_range_eq RD
    (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s) hj₀ hj₁
    (lowerEmbedding_range G φ edge (P (∅, false)) hprofile) (upperEmbedding_range edge hR s)
    key selection u c

end Retained

end JainFirst.Unconditional.CrossBlock.RetainedMember
