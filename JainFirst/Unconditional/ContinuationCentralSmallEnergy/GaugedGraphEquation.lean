module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.PhysicalGraphEquation
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.GraphGauge
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pullback

/-! The actual gauged graph solves the homogeneous equation obtained by
pulling back the physical continuation graph structure. -/

@[expose] public noncomputable section

open Function Filter Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open Floer Floer.V4 JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)
  {F : Type} [Fintype F]

local notation "R2" => (ℝ × ℝ)
local notation "M" => CobordismFixedBoundaryAmbient (F → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel F))
local notation "Ib" => 𝓘(ℝ, R2)
local notation "Ig" => ModelWithCorners.prod 𝓘(ℝ, R2) I

/-- Pull back the actual physical graph structure, including its original
Hamiltonian, by the prescribed tapered gauge over the unchanged source. -/
def continuationGaugedGraphACS {form : SmoothTwoForm I M}
    (hf : form.IsNondegenerate) (D : ContinuationData form) :
    SmoothAlmostComplexStructure Ig (R2 × M) :=
  SmoothAlmostComplexStructure.pullback (physicalGraphGauge W forward)
    (continuationPhysicalGraphACS hf D)

theorem continuation_gauged_graph_equation {form : SmoothTwoForm I M}
    (hf : form.IsNondegenerate) {D : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D lower upper input output) {z : R2} (hz : z ∈ openStrip) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      ((continuationGaugedGraphACS W forward hf D).almostComplexStructureAt
        (straightenedSourceGraph W forward u.map z))
      (mfderiv Ib Ig (straightenedSourceGraph W forward u.map) z).toLinearMap := by
  let w := straightenedSourceGraph W forward u.map
  let G := physicalGraphGauge (F := F) W forward
  let Jp := continuationPhysicalGraphACS hf D
  let Jg := continuationGaugedGraphACS W forward hf D
  have hOpen : IsOpen (openStrip : Set R2) := isOpen_Ioo.preimage continuous_snd
  have hsz : z ∈ closedStrip := ⟨hz.1.le, hz.2.le⟩
  have hnb : (closedStrip : Set R2) ∈ 𝓝 z :=
    Filter.mem_of_superset (hOpen.mem_nhds hz) (fun _ he ↦ ⟨he.1.le, he.2.le⟩)
  have hw : MDifferentiableAt Ib Ig w z :=
    ((straightenedSourceGraph_smooth W forward u.map u.smooth z hsz).mdifferentiableWithinAt
      (by simp)).mdifferentiableAt hnb
  have hrec : (G ∘ w) =ᶠ[𝓝 z] fun q ↦ (q, stripMap u.map q) :=
    Filter.eventually_of_mem hnb (fun _ hq ↦ physicalGraphGauge_recover W forward u.map hq)
  have hchain := mfderiv_comp z (G.contMDiff.mdifferentiableAt (by simp)) hw
  have hder : mfderiv Ib Ig (G ∘ w) z = mfderiv Ib Ig (fun q ↦ (q, stripMap u.map q)) z :=
    hrec.mfderiv_eq
  rw [hder] at hchain
  have hrec0 : G (w z) = (z, stripMap u.map z) := physicalGraphGauge_recover W forward u.map hsz
  have hp := continuation_physical_graph_equation hf u hz
  rw [isComplexLinearMap_stdComplexLine_iff] at hp ⊢
  simp only [ContinuousLinearMap.coe_coe, SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
    stdComplexLineReal_eq, stdComplexLineImag_eq] at hp ⊢
  have hinj : Injective (mfderiv Ig Ig G (w z)) := by
    rw [← G.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (G.mfderivToContinuousLinearEquiv (by simp) (w z)).injective
  apply hinj
  change mfderiv Ig Ig G (w z) (mfderiv Ib Ig w z (0, 1)) =
    mfderiv Ig Ig G (w z) (Jg (w z) (mfderiv Ib Ig w z (1, 0)))
  have hpull := SmoothAlmostComplexStructure.mfderiv_pullback_apply G Jp
    (w z) (mfderiv Ib Ig w z (1, 0))
  rw [show Jg = SmoothAlmostComplexStructure.pullback G Jp from rfl, hpull, hrec0]
  exact (DFunLike.congr_fun hchain (0,1)).symm.trans
    (hp.trans (congrArg (Jp (z, stripMap u.map z)) (DFunLike.congr_fun hchain (1,0))))

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.continuation_gauged_graph_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.continuation_gauged_graph_equation
