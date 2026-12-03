module

public import JainFirst.Pairwise.TrineKleinHilbertFamily
public import JainFirst.Pairwise.TrineHeightFrozenEndGraphs
public import JainFirst.Pairwise.TrineHeightFrozen
import all JainFirst.Pairwise.TrineHeightFrozenEndGraphs
import all JainFirst.Pairwise.TrineKleinPerturbations
import all JainFirst.Native.NativeCompatibleCayleyFamily

/-!
# A concrete symmetric first-height Hilbert family

The zero Cayley coefficient of the round datum supplies the base of one
actual compatible Hilbert family. Its cutoff is nonzero precisely off a
fixed frozen neighbourhood. Every member has the prescribed Hamiltonian,
round end germs, and the two required symmetries. Every nonstationary strip
meets the free perturbation region.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.TrineAmbient

open JainFirst.Analysis Floer Floer.V4 Native.Slice.Block.F3

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 170000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Iₜ" => ModelWithCorners.prod (𝓘(ℝ)) I₃
local notation "Time" => ℝ × TrineProduct
local notation "Ambient" => Fin 3 → Vec3
local notation "End" => TrineArcFibre →L[ℝ] TrineArcFibre
local notation "EndAt" x:max => TangentSpace I₃ x →L[ℝ] TangentSpace I₃ x
local notation "J₀" => triangleProductStructure
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "Λ" => HilbertParameters

/-- A literal compatible family with its cutoff and symmetry data. The
constructor below supplies this record without any strip-regularity input. -/
structure TrineKleinHilbertHeightFamily (ε : ℝ) where
  frozenRadius : ℝ
  frozenRadius_pos : 0 < frozenRadius
  frozenRadius_le : frozenRadius ≤ exactFrozenEndRadius
  compact : Compacts (ℝ × Ambient)
  cutoff : ℝ × Ambient → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  compact_contains : Icc (0 : ℝ) 1 ×ˢ range trineSpatialInclusion ⊆
    interior (compact : Set (ℝ × Ambient))
  parameterRadius : ℝ
  parameterRadius_pos : 0 < parameterRadius
  data : Λ → StripData trineProductForm
  height : ∀ b t p, (data b).hamiltonian (t, p) = firstSphereHeightHamiltonian ε p
  smooth : JointStripComplexSmooth (fun b ↦ (data b).complexStructure)
  coefficient : ∀ (b : Λ) (q : Time),
    (fun C : EndAt q.2 ↦
      C.toLinearMap ∈ ((hσ).symplecticFormAt q.2).compatibleCayleyBall
        ((J₀).almostComplexStructureAt q.2) ∧
      (data b).complexStructure.tangentEndomorphism q =
        compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2) C)
      (trineKleinHilbertCoefficient compact cutoff
        ((OpenPartialHomeomorph.univBall (0 : Λ) parameterRadius) b) q)
  cutoff_free : ∀ q : Time, cutoff (q.1, trineSpatialInclusion q.2) ≠ 0 ↔
    q ∈ trineHeightFreeRegion frozenRadius
  frozen : ∀ (b : Λ) (q : Time), q.2 ∈ frozenEndRegion frozenRadius →
    (data b).complexStructure.tangentEndomorphism q = (J₀).toEndomorphism q.2
  antipode : ∀ (b : Λ) (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    (data b).complexStructure.tangentEndomorphism (t, ambientAntipode p)
      (mfderiv I₃ I₃ ambientAntipode p v) =
        -mfderiv I₃ I₃ ambientAntipode p ((data b).complexStructure.tangentEndomorphism (t, p) v)
  swap : ∀ (b : Λ) (t : ℝ) (p : TrineProduct) (v : TangentSpace I₃ p),
    (data b).complexStructure.tangentEndomorphism (t, swapLast p)
      (mfderiv I₃ I₃ swapLast p v) =
        mfderiv I₃ I₃ swapLast p ((data b).complexStructure.tangentEndomorphism (t, p) v)
  escape : ∀ (b : Λ) (input output : HamiltonianChord (data b) globalTrine globalEquators)
    (u : Strip (data b) input output), u.Nonstationary →
      ∃ z ∈ Floer.openStrip, stripMap u.map z ∉ frozenEndRegion frozenRadius

namespace TrineKleinHilbertHeightFamily

variable {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)

/-- The parameter changes only the compatible structure. -/
theorem hamiltonian_eq (a b : Λ) : (F.data a).hamiltonian = (F.data b).hamiltonian := by
  ext q
  exact (F.height a q.1 q.2).trans (F.height b q.1 q.2).symm

/-- Each end has an explicit common round neighbourhood. -/
theorem roundEnds (a : Λ) (k : Bool × Bool) :
    ∃ U : Set TrineProduct, IsOpen U ∧ globalArcEndPoint k.1 k.2 ∈ U ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
        (F.data a).complexStructure.tangentEndomorphism (t, p) v = J₀ p v := by
  refine ⟨ball (globalArcEndPoint k.1 k.2) F.frozenRadius, isOpen_ball,
    mem_ball_self F.frozenRadius_pos, fun t _ p hp v ↦ ?_⟩
  rw [F.frozen a (t, p) (mem_iUnion.mpr ⟨k, ball_subset_closedBall hp⟩)]

end TrineKleinHilbertHeightFamily

/-- One actual first-height family, with a frozen radius chosen before the
family and before all of its strips. No analytic regularity is assumed. -/
theorem exists_trineKleinHilbertHeightFamily (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi) :
    Nonempty (TrineKleinHilbertHeightFamily ε) := by
  obtain ⟨rFrozen, hrFrozen, hrSmall, hEscape⟩ :=
    exists_trineHeight_frozenEndRadius_nonstationary_leaves ε hε hπ
  have hC₀ : ∀ q : Time, ((0 : ∀ q : Time, EndAt q.2) q).toLinearMap ∈
      ((hσ).symplecticFormAt q.2).compatibleCayleyBall ((J₀).almostComplexStructureAt q.2) :=
    fun q ↦ (triangleProductStructure_compatible.compatibleAt q.2).tames.zero_mem_compatibleCayleyBall
  have hSmooth₀ : ContMDiff Iₜ ((I₃).prod 𝓘(ℝ, End)) ∞
      (fun q : Time ↦ TotalSpace.mk' End (E := fun x : TrineProduct ↦ EndAt x) q.2
        ((0 : ∀ q : Time, EndAt q.2) q)) :=
    (contMDiff_zeroSection ℝ (fun x : TrineProduct ↦ EndAt x)).comp contMDiff_snd
  have hBase (q : Time) : (heightData ε).complexStructure.tangentEndomorphism q =
      compatibleCayleyFormula (show End from (J₀).toEndomorphism q.2)
        ((0 : ∀ q : Time, EndAt q.2) q) := by
    ext v
    simp only [Pi.zero_apply, compatibleCayleyFormula, add_zero, sub_zero, Ring.inverse_one,
      mul_one]
    exact heightData_structure ε q.1 q.2 v
  obtain ⟨K, χ, r, pair, hKI, hχ, hr, hCut, hH, hSmooth, hCoeff, _hZero,
      hOff, hρ, hP⟩ :=
    exists_trineKleinHilbertFamily (heightData ε) 0 hC₀ hSmooth₀ hBase
      (nativeEndPullback_zero _) (nativeEndPullback_zero _)
      (isOpen_trineHeightFreeRegion rFrozen) (trineHeightFreeRegion_subset_time rFrozen)
      (ambientAntipode_mem_trineHeightFreeRegion rFrozen)
      (swapLast_mem_trineHeightFreeRegion rFrozen)
  have hHeight (b : Λ) (t : ℝ) (p : TrineProduct) :
      (pair b).hamiltonian (t, p) = firstSphereHeightHamiltonian ε p := by
    rw [hH]
    exact heightData_hamiltonian ε t p
  refine ⟨⟨rFrozen, hrFrozen, hrSmall, K, χ, hχ, hKI, r, hr, pair, hHeight, hSmooth,
    ?_, hCut, ?_, hρ, hP, ?_⟩⟩
  · intro b q
    simpa only [Pi.zero_apply, zero_add] using hCoeff b q
  · intro b q hq
    rw [hOff b q (fun h ↦ h.2 hq)]
    ext v
    exact heightData_structure ε q.1 q.2 v
  · intro b input output u hu
    exact hEscape (pair b) (hHeight b) input output u hu

end JainFirst.Pairwise.TrineAmbient
