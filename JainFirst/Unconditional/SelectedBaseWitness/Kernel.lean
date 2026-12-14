module

public import JainFirst.Unconditional.SelectedEdgeReplacement.Incoming
public import JainFirst.Pairwise.GenericGraphCirculation
public import JainFirst.Unconditional.OrdinaryStage.BaseStage
public import JainFirst.Unconditional.ContinuationEndpointCompactness.FixedCompactOrdinary
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Pairwise.GraphNativeFiniteCount
public import JainFirst.Unconditional.MovingTotalHomotopy.Ends
import all JainFirst.Pairwise.FiniteStageCountEndpoint
import all JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Pairwise.NativeGraphStrips

/-! The constant vector on the nonempty empty-stage generator space lies outside the image. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst.Unconditional.SelectedBaseWitness

open SelectedEdgeReplacement ContinuationEndpointCompactness SelectedWeight StageRegularity
open JainFirst.Pairwise.GenericCirculation

open JainFirst.Floer JainFirst.Floer.SplitProduct JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeTorusWeights
  JainFirst.Pairwise.TrineAmbient JainFirst.Analysis JainFirst.NativeInterface.V2
  JainFirst.Unconditional.OrdinaryStage

set_option quotPrecheck false
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4096

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (hb : G.Bridgeless) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {a : HilbertParameters} (P : OrdinaryStageFamily G φ axes F a)
    {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}

local notation "Ch" => HamiltonianChord (P.data ∅) G.vertexConstraint (edgeStage (∅ : Finset E))

open JainFirst.Pairwise.TrineReindex JainFirst.Unconditional.PSS
  JainFirst.Unconditional.MovingTotalHomotopy

local notation "Loc" => HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true)
local notation "ord" => (fun x y : Ch ↦ IsolatedStrip x y)
local notation "terms" f:max => (fun q ↦ (stageModuliWeight G φ f q.val : Coeff E))

local notation "generic" => circulation G hb

def ZeroBase : Prop :=
  ∀ [_fo : ∀ x y, Fintype (ord x y)], count ord (terms generic) = 0

theorem one_outside (h : ZeroBase G hb φ P)
    [fx : Fintype Ch] [fo : ∀ x y, Fintype (ord x y)] :
    let d := (count ord (terms generic)).mulVecLin
    d (fun _ ↦ 1) = 0 ∧ ∀ y, d y ≠ fun _ ↦ 1 := by
  obtain ⟨x⟩ := baseNonempty G φ axes F a P
  have hz : (count ord (terms generic)).mulVecLin = 0 := by
    have hzero : count ord (terms generic) = 0 := h
    rw [hzero]
    simp
  intro d
  change d = 0 at hz
  rw [hz]
  refine ⟨rfl,fun y hy ↦ ?_⟩
  exact (zero_ne_one : (0 : Coeff E) ≠ 1) (congrFun hy x)

theorem base_failure (h : ZeroBase G hb φ P) :
    ¬ StageExact G φ generic ∅ (P.data ∅) := by
  rintro ⟨fx,fo,hinc⟩
  obtain ⟨hz,hout⟩ := one_outside G hb φ P h
  obtain ⟨y,hy⟩ := hinc _ hz
  exact hout y hy

theorem base_witness
    (hp : OriginalLocalPacket ε hε hπ rate δ F a)
    (hw : StageWeight G φ P δ) (hg : AllStripsRegular G φ P hw)
    (h : ZeroBase G hb φ P) :
    ∃ (fx : Fintype Ch) (fo : ∀ i o : Ch, Fintype (IsolatedStrip i o)),
      let _ := fx
      let _ := fo
      let d := (count ord (terms generic)).mulVecLin
      ∃ x, d x = 0 ∧ ∀ y, d y ≠ x := by
  classical
  obtain ⟨fc,fa⟩ := fixedCompact_ordinary_endpoint_finite G φ P hw
    (fun s hs i o u _ ↦ hg s hs i o u) hp ∅
  let fx : Fintype Ch := @Fintype.ofFinite _ fc
  let fo : ∀ i o : Ch, Fintype (IsolatedStrip i o) := fun i o ↦ @Fintype.ofFinite _ (fa i o)
  exact ⟨fx,fo,fun _ ↦ 1,one_outside G hb φ P h⟩

end JainFirst.Unconditional.SelectedBaseWitness
