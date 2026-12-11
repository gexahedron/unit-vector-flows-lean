module

public import JainFirst.Unconditional.ContinuationHomotopySmallEnergy.GaugeFamily
public import JainFirst.Unconditional.ContinuationChordEnds.Reading

import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ContMDiff

/-!
# The exact graph of a locally defined original continuation solution

Only the equation and the two boundary labels on the requested source ball
are needed. A translated homotopy strip need not be a global solution of
either one-way problem. This local formulation keeps that distinction.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationHomotopySmallEnergy

open Floer Floer.V4 _root_.JainFirst.Pairwise Pairwise.GraphTrace
  Pairwise.NativeCylindricalSelectedComparison Pairwise.NativeRelativeContinuation
  ContinuationCentralSmallEnergy ContinuationChordEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

section Physical

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- The native local equation gives the literal physical graph equation. -/
theorem raw_physical_graph_equation (hf : form.IsNondegenerate)
    (D : ContinuationData form) {w : R2 → M} {z : R2}
    (hw : MDifferentiableAt Ib I w z) (he : ContinuationEquationAt D w z) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((continuationPhysicalGraphACS hf D).almostComplexStructureAt (z, w z))
      (mfderiv Ib Ig (fun q ↦ (q, w q)) z).toLinearMap := by
  have hg (v : R2) : mfderiv Ib Ig (fun q ↦ (q, w q)) z v =
      (v, mfderiv Ib I w z v) := by
    change mfderiv Ib Ig (fun q ↦ (id q, w q)) z v = _
    rw [mfderiv_prodMk mdifferentiableAt_id hw, mfderiv_id]
    rfl
  rw [continuationEquationAt_iff] at he
  let X := form.hamiltonianVectorField (fun x ↦ D.hamiltonian (z, x)) (w z)
  let J := D.complexStructure.tangentEndomorphism (z, w z)
  have he' : mfderiv Ib I w z (1,0) + J (mfderiv Ib I w z (0,1) - X) = 0 := he
  have h := congrArg J he'
  rw [map_add, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,
    map_zero] at h
  have ht : mfderiv Ib I w z (0,1) = J (mfderiv Ib I w z (1,0)) + X := by
    have hs : J (mfderiv Ib I w z (1,0)) = mfderiv Ib I w z (0,1) - X := by
      exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)
    exact (sub_eq_iff_eq_add).1 hs.symm
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp only [ContinuousLinearMap.coe_coe, stdComplexLineReal_eq, stdComplexLineImag_eq,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
  let B := (continuationPhysicalGraphACS hf D).toEndomorphism (z,w z)
  refine (hg (0,1)).trans (?_ : _ = B _)
  refine Eq.trans ?_ (congrArg B (hg (1,0)).symm)
  change _ = physicalGraphEndomorphism ((AlmostComplexStructure.product ℝ).constSmooth)
    D.complexStructure _ (z, w z) _
  rw [physicalGraphEndomorphism_apply]
  simp only [AlmostComplexStructure.constSmooth_apply, AlmostComplexStructure.product_apply,
    neg_zero, zero_smul, sub_zero, one_smul]
  exact Prod.ext rfl ht

end Physical

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I
local notation "form" => (nativeLiftedCollarForm.prod (sphereProductForm F))

variable (κ : ℝ × R2 → ℝ) (hκ : ContDiff ℝ ∞ κ)

def parameterStraightenedGraph (a : ℝ) (w : R2 → M) : R2 → R2 × M :=
  (parameterGauge W κ hκ a).symm ∘ fun z ↦ (z, w z)

theorem parameterStraightenedGraph_read (a : ℝ) (w : R2 → M) (z : R2) :
    parameterStraightenedGraph W κ hκ a w z =
      (z, planarGaugeMotion W (-κ (a, z)) (w z)) := rfl

theorem parameterStraightenedGraph_smooth {w : R2 → M} {S : Set R2}
    (a : ℝ) (hw : ContMDiffOn Ib I 3 w S) :
    ContMDiffOn Ib Ig 3 (parameterStraightenedGraph W κ hκ a w) S :=
  ((parameterGauge W κ hκ a).symm.contMDiff.of_le (by simp)).comp_contMDiffOn
    (contMDiffOn_id.prodMk hw)

theorem parameterStraightenedGraph_recover (a : ℝ) (w : R2 → M) (z : R2) :
    parameterGauge W κ hκ a (parameterStraightenedGraph W κ hκ a w z) = (z,w z) :=
  (parameterGauge W κ hκ a).apply_symm_apply _

/-- The full locally solved equation survives the actual inverse gauge. -/
theorem parameterStraightenedGraph_equation (hf : (form).IsNondegenerate)
    (D : SmoothFamily form) (a : ℝ) {w : R2 → M} {z : R2}
    (hw : MDifferentiableAt Ib I w z)
    (he : ContinuationEquationAt (D.data a) w z) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((parameterGaugedStructure W κ hκ hf D a).almostComplexStructureAt
        (parameterStraightenedGraph W κ hκ a w z))
      (mfderiv Ib Ig (parameterStraightenedGraph W κ hκ a w) z).toLinearMap := by
  let G := parameterGauge (F := F) W κ hκ a
  let v := parameterStraightenedGraph W κ hκ a w
  let Jp := continuationPhysicalGraphACS hf (D.data a)
  let Jg := parameterGaugedStructure W κ hκ hf D a
  have hv : MDifferentiableAt Ib Ig v z :=
    (G.symm.contMDiff.mdifferentiableAt (by simp)).comp z
      (mdifferentiableAt_id.prodMk hw)
  have hchain := mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) hv
  have hrec : G ∘ v = fun q ↦ (q,w q) :=
    funext (parameterStraightenedGraph_recover W κ hκ a w)
  rw [hrec] at hchain
  have hrec0 : G (v z) = (z,w z) := parameterStraightenedGraph_recover W κ hκ a w z
  have hp := raw_physical_graph_equation hf (D.data a) hw he
  rw [isComplexLinearMap_stdComplexLine_iff] at hp ⊢
  simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq] at hp ⊢
  have hinj : Injective (mfderiv Ig Ig G (v z)) := by
    rw [← G.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (G.mfderivToContinuousLinearEquiv (by simp) (v z)).injective
  apply hinj
  change mfderiv Ig Ig G (v z) (mfderiv Ib Ig v z (0,1)) =
    mfderiv Ig Ig G (v z) (Jg (v z) (mfderiv Ib Ig v z (1,0)))
  have hpull := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jp
    (v z) (mfderiv Ib Ig v z (1,0))
  rw [show Jg = SmoothAlmostComplexStructure.pullback G Jp from rfl, hpull, hrec0]
  exact (DFunLike.congr_fun hchain (0,1)).symm.trans
    (hp.trans (congrArg (Jp (z,w z)) (DFunLike.congr_fun hchain (1,0))))

/-- The given physical lower trace is straightened to the same fixed label. -/
theorem parameterStraightenedGraph_lower (a : ℝ) (w : R2 → M)
    {L : Set M} {z : R2} (hz : z.2 = 0)
    (hL : w z ∈ planarGaugeMotion W (κ (a,z)) '' L) :
    parameterStraightenedGraph W κ hκ a w z ∈ {q : R2 | q.2 = 0} ×ˢ L := by
  rcases hL with ⟨x,hx,hxe⟩
  refine ⟨hz, ?_⟩
  change planarGaugeMotion W (-κ (a,z)) (w z) ∈ L
  rw [← hxe, planarGaugeMotion_add, neg_add_cancel, planarGaugeMotion_zero]
  exact hx

/-- The upper trace is literally unchanged because its clock is zero. -/
theorem parameterStraightenedGraph_upper (a : ℝ) (w : R2 → M)
    {L : Set M} {z : R2} (hz : z.2 = 1) (hclock : κ (a,z) = 0) (hL : w z ∈ L) :
    parameterStraightenedGraph W κ hκ a w z ∈ {q : R2 | q.2 = 1} ×ˢ L := by
  refine ⟨hz, ?_⟩
  change planarGaugeMotion W (-κ (a,z)) (w z) ∈ L
  rw [hclock, neg_zero, planarGaugeMotion_zero]
  exact hL

end JainFirst.Unconditional.ContinuationHomotopySmallEnergy
