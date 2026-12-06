module

public import JainFirst.Unconditional.TrineCoherentCorrections.Continuity
public import JainFirst.Pairwise.NativeBaseStageOriginalPacket

/-!
# The coherent local-S correction family: selection, made once

Blueprint action `strip-gluing--trine-coherent-corrections`.

`exists_trineCoherentCorrectionFamily_of_originalPackets`: for the original finite family `A` of the local
trine datum (complete finite carrier, original weight `δ`, rate, offset constant `A.error_constant`,
inverse families, splices, charts, planes, alignments and source identifications `A.source_data`) and
the two-phase slices `Csl` of `gluing-uniqueness--trine-phase-slices`, the one premise — the recorded
statement of `uniform-right-inverse--trine-phase-slice`, here in its weakest form
`UniformSliceInverseAtOriginalPackets` — gives the family `TrineCoherentCorrectionFamily A hδ Csl`.
The remaining hypotheses are those of the proved theorems it applies (finiteness of the carrier,
`0 ≤ δ`, `0 < rate`, and the height/round-end facts of the datum used by the equation continuity).

Corollaries: the same under `UniformSliceInverse` and `UniformSliceIsomorphism`; the existential
packaging over the slices; and at the selected datum of `originalLocalPacket_selector` (witnesses
`rate`, `δ`, `F`, `a` and `OriginalLocalPacket`), where the premise is the only further hypothesis.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.TrineCoherentCorrections

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Floer.SplitProduct JainFirst.NativeInterface.V2
  JainFirst.Analysis JainFirst.Pairwise.TrineAmbient JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ rate : ℝ}

/-- The pre-family with the continuity clause is the family. -/
def TrineCoherentPreFamily.toFamily {A : TrineHeightSourceGluingFiniteFamilyData D δ rate}
    {hδ : 0 ≤ δ}
    {Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}
    (P : TrineCoherentPreFamily A hδ Csl) {ρE : ℝ} (hρE : P.radius < ρE)
    (hLocal : ∀ (b : TrineHeightBrokenConfigurations D) (a : Ici (A.source_data b).neck),
      P.neck ≤ (a : ℝ) →
      JainFirst.Pairwise.NativeTrineRestoredEquation.LocalEquationContinuity
        (A.source_data b) hδ ρE a) :
    TrineCoherentCorrectionFamily A hδ Csl where
  radius := P.radius
  radius_pos := P.radius_pos
  bound := P.bound
  bound_pos := P.bound_pos
  neck := P.neck
  original_neck_le := P.original_neck_le
  parameter_neck_le := P.parameter_neck_le
  slice_neck_le := P.slice_neck_le
  right_inverse := P.right_inverse
  inverse_eq := P.inverse_eq
  inverse_norm := P.inverse_norm
  inverse_range := P.inverse_range
  correction := P.correction
  correction_mem := P.correction_mem
  correction_region := P.correction_region
  correction_range := P.correction_range
  equation_zero := P.equation_zero
  correction_norm := P.correction_norm
  unique_in_range := P.unique_in_range
  continuous_carried := fun b a _ ↦ P.continuous_carried hρE hLocal b a

/-- **The coherent local-S correction family, selected once** (weakest premise). -/
theorem exists_trineCoherentCorrectionFamily_of_originalPackets
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightSourceGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ) (hrate : 0 < rate)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ)
    (hInv : UniformSliceInverseAtOriginalPackets A hδ Csl) :
    Nonempty (TrineCoherentCorrectionFamily A hδ Csl) := by
  have hEq := JainFirst.Pairwise.NativeTrineRestoredEquation.exists_finite_continuous_restoredEquation_ray
    A.toTrineHeightGluingFiniteFamilyData A.source_data hδ ε hε hπ hH hRound
  refine Exists.elim hEq fun NE hNE ↦ Exists.elim hNE fun ρE hρE ↦ ?_
  refine Exists.elim (exists_trineCoherentPreFamily A hδ hrate Csl hInv hρE.1 NE)
    fun P hP ↦ ?_
  exact ⟨P.toFamily hP.1 fun b a ha ↦ hρE.2.2 b a (hP.2.trans ha)⟩

/-- The same under the right-inverse form of the premise (all original packets). -/
theorem exists_trineCoherentCorrectionFamily
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightSourceGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ) (hrate : 0 < rate)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ)
    (hInv : UniformSliceInverse A hδ Csl) :
    Nonempty (TrineCoherentCorrectionFamily A hδ Csl) :=
  exists_trineCoherentCorrectionFamily_of_originalPackets A hδ hrate ε hε hπ hH hRound Csl
    hInv.atOriginalPackets

/-- The same under the literal isomorphism form of the recorded statement. -/
theorem exists_trineCoherentCorrectionFamily_of_isomorphism
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightSourceGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ) (hrate : 0 < rate)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ)
    (hInv : UniformSliceIsomorphism A hδ Csl) :
    Nonempty (TrineCoherentCorrectionFamily A hδ Csl) :=
  exists_trineCoherentCorrectionFamily_of_originalPackets A hδ hrate ε hε hπ hH hRound Csl
    hInv.uniformSliceInverse.atOriginalPackets

/-- Existential packaging over the two-phase slices (weakest premise). -/
theorem exists_slices_trineCoherentCorrectionFamily
    [Finite (TrineHeightBrokenConfigurations D)]
    (A : TrineHeightSourceGluingFiniteFamilyData D δ rate) (hδ : 0 ≤ δ) (hrate : 0 < rate)
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ k : Bool × Bool, ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀,
        ∀ w : TangentSpace I₃ p,
          D.complexStructure.tangentEndomorphism (t,p) w = triangleProductStructure p w)
    (hInv : ∃ Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ,
      UniformSliceInverseAtOriginalPackets A hδ Csl) :
    ∃ Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ,
      Nonempty (TrineCoherentCorrectionFamily A hδ Csl) :=
  hInv.elim fun Csl h ↦
    ⟨Csl, exists_trineCoherentCorrectionFamily_of_originalPackets A hδ hrate ε hε hπ hH hRound Csl h⟩

/-! ## At the selected datum -/

section Selected

open JainFirst.Pairwise.NativeBaseStage

/-- The complete finite carrier of the selected datum is finite (from its original packet). -/
theorem finite_brokenConfigurations_of_originalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ}
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a) :
    Finite (TrineHeightBrokenConfigurations (F.data a)) := by
  obtain ⟨_, _, _, _, _, _, hFinite, _⟩ := hPacket
  have : Finite (HamiltonianChord (F.data a) globalTrine globalEquators) :=
    Finite.of_equiv (Bool × Bool) (prescribedHeightChordEquiv (F.data a) ε (F.height a) hε hπ)
  exact trineHeightBrokenConfigurations_finite hFinite

/-- **At the selected datum** (witnesses `rate`, `δ`, `F`, `a`, `OriginalLocalPacket` of
`originalLocalPacket_selector`): for every original finite family `A`, every choice of two-phase slices
and the premise, the family exists. No further hypothesis. -/
theorem exists_trineCoherentCorrectionFamily_of_originalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ} (hrate : 0 < rate) (hδ : 0 < δ)
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
    (Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le)
    (hInv : UniformSliceInverseAtOriginalPackets A hδ.le Csl) :
    Nonempty (TrineCoherentCorrectionFamily A hδ.le Csl) := by
  have := finite_brokenConfigurations_of_originalLocalPacket ε hε hπ F a hPacket
  exact exists_trineCoherentCorrectionFamily_of_originalPackets A hδ.le hrate ε hε hπ
    (F.height a) (F.roundEnds a) Csl hInv

/-- At the selected datum, existential packaging over the two-phase slices. -/
theorem exists_slices_trineCoherentCorrectionFamily_of_originalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {rate δ : ℝ} (hrate : 0 < rate) (hδ : 0 < δ)
    (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F a)
    (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
    (hInv : ∃ Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le,
      UniformSliceInverseAtOriginalPackets A hδ.le Csl) :
    ∃ Csl : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le,
      Nonempty (TrineCoherentCorrectionFamily A hδ.le Csl) :=
  hInv.elim fun Csl h ↦ ⟨Csl,
    exists_trineCoherentCorrectionFamily_of_originalLocalPacket ε hε hπ hrate hδ F a hPacket A Csl h⟩

end Selected

end JainFirst.Unconditional.TrineCoherentCorrections
