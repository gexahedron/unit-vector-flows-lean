module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseSelected
public import JainFirst.Unconditional.TrineCoherentCorrections.Main

/-! Read the newly constructed sliced inverse as the existing coherent
correction premise. This keeps the original selector, original offset
packets, original weight, and the same two physical phase functionals. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open scoped ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.NativeBaseStage
open JainFirst.Unconditional.TrineCoherentCorrections

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "Y" => StripLp (E := TrineArcFibre) 4
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {δ rate : ℝ}
  {A : TrineHeightSourceGluingFiniteFamilyData D δ rate} {hδ : 0 ≤ δ}
  {Φ : ∀ b, TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ}

private theorem retainedCentreSliceIso {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (D' : X →L[ℝ] Z) (Λ : X →L[ℝ] (ℝ × ℝ)) (S : Submodule ℝ X) (M : ℝ)
    (h : RetainedPhysicalSlicedAt D' Λ S M) (hPhase : ∀ x ∈ S, Λ x = 0) :
    ∃ e : ↥S ≃L[ℝ] Z,
      (∀ x : ↥S, e x = D' (x : X)) ∧ ∀ y : Z, ‖(e.symm y : X)‖ ≤ M * ‖y‖ := by
  obtain ⟨Q,hDQ,hRange,hBound,hAug,_,_,_⟩ := h
  have hInto (y : Z) : Q y ∈ S := hRange ▸ (show Q y ∈ Q.range from ⟨y,rfl⟩)
  have hZero (x : X) (hx : x ∈ S) (hxD : D' x = 0) : x = 0 := by
    have hp : (D'.prod Λ) x = 0 := Prod.ext hxD (hPhase x hx)
    exact hAug.injective (hp.trans ((D'.prod Λ).map_zero).symm)
  let Ds : ↥S →L[ℝ] Z := D'.comp S.subtypeL
  let Qs : Z →L[ℝ] ↥S := Q.codRestrict S hInto
  have hRight : RightInverse Qs Ds := fun y ↦ DFunLike.congr_fun hDQ y
  have hLeft : LeftInverse Qs Ds := by
    intro x
    let v : ↥S := Qs (Ds x)
    have hImage : D' (v : X) = D' (x : X) := hRight (Ds x)
    apply Subtype.ext
    change (v : X) = (x : X)
    apply sub_eq_zero.mp
    apply hZero _ (S.sub_mem v.property x.property)
    exact (map_sub D' (v : X) (x : X)).trans (sub_eq_zero.mpr hImage)
  let e := ContinuousLinearEquiv.equivOfInverse Ds Qs hLeft hRight
  refine ⟨e,fun _ ↦ rfl,fun y ↦ ?_⟩
  change ‖Q y‖ ≤ M * ‖y‖
  exact (Q.le_opNorm y).trans (mul_le_mul_of_nonneg_right hBound (norm_nonneg y))

private theorem originalBranchPhysicalPhases_vanish
    (b : TrineHeightBrokenConfigurations D) (ℓ : ℝ)
    (x : Source (A.branches b).inverse ℓ)
    (hx : x ∈ twoPhaseSlice (A.branches b).inverse (Φ b) ℓ) :
    originalBranchPhysicalPhases A hδ Φ b ℓ x = 0 := by
  have hl := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).1
  have hr := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hx).2
  exact Prod.ext hl hr

/-- The literal blueprint statement, in the existing all-packet isomorphism
interface: restrict the proved inverse's codomain, not its domain or weight. -/
theorem HasUniformOriginalTrinePhysicalSliceInverse.uniformSliceIsomorphism
    (h : HasUniformOriginalTrinePhysicalSliceInverse A hδ Φ) :
    UniformSliceIsomorphism A hδ Φ := by
  obtain ⟨M,hM,N,_,_,hI⟩ := h
  refine ⟨M,hM,N,?_⟩
  intro b ℓ hℓ Z
  exact retainedCentreSliceIso (centreDerivative (A.branches b).inverse Z)
    (originalBranchPhysicalPhases A hδ Φ b ℓ) (twoPhaseSlice (A.branches b).inverse (Φ b) ℓ) M
    (hI b ℓ hℓ Z) (originalBranchPhysicalPhases_vanish (A := A) (hδ := hδ) (Φ := Φ) b ℓ)

/-- The precise premise of `exists_trineCoherentCorrectionFamily_of_originalPackets`,
for the very same phase choices and `A.corrections` tube packets. -/
theorem HasUniformOriginalTrinePhysicalSliceInverse.atOriginalPackets
    (h : HasUniformOriginalTrinePhysicalSliceInverse A hδ Φ) :
    UniformSliceInverseAtOriginalPackets A hδ Φ :=
  h.uniformSliceIsomorphism.uniformSliceInverse.atOriginalPackets

/-- Choose the original local datum only once. Its new uniformly sliced
inverse discharges the sole correction premise without a new phase choice. -/
theorem exists_trineCoherentCorrectionFamily_on_selectedOriginalLocalPacket
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) {β : ℝ} (hβ : 0 < β) :
    ∃ rate > (0 : ℝ), ∃ (δ : ℝ) (hδ : 0 < δ), δ < β ∧
      ∃ κG : ℝ, δ < κG ∧ OriginalTrineMiddleCap ε κG ∧
      ∃ (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters),
        ∃ (A : TrineHeightSourceGluingFiniteFamilyData (F.data a) δ rate)
          (Φ : ∀ b : TrineHeightBrokenConfigurations (F.data a),
            TrinePhysicalTwoPhaseSlices (A.branches b).inverse (A.source_data b) hδ.le),
          OriginalLocalPacket ε hε hπ rate δ F a ∧
          (∀ b, A.parameter_neck ≤ (Φ b).neck) ∧
          HasUniformOriginalTrinePhysicalSliceInverse A hδ.le Φ ∧
          Nonempty (TrineCoherentCorrectionFamily A hδ.le Φ) := by
  obtain ⟨rate,hRate,δ,hδ,hβδ,κG,hδG,hCap,F,a,A,Φ,hPacket,hNeck,hInv⟩ :=
    exists_trinePhysicalSliceInverse_on_selectedOriginalLocalPacket ε hε hπ hβ
  exact ⟨rate,hRate,δ,hδ,hβδ,κG,hδG,hCap,F,a,A,Φ,hPacket,hNeck,hInv,
    exists_trineCoherentCorrectionFamily_of_originalLocalPacket
      ε hε hπ hRate hδ F a hPacket A Φ hInv.atOriginalPackets⟩

end JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
