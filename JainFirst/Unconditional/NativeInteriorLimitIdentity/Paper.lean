module

public import JainFirst.Unconditional.NativeInteriorLimitIdentity.RetainedStage
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.RetainedTrine
public import JainFirst.Unconditional.NativeInteriorLimitIdentity.FibreReadback

/-! The paper's entire interior/quotient equivalence on the
one selected local height datum and the same retained ordinary family. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer NativeInterface.V2 Analysis JainFirst.Pairwise JainFirst.Pairwise.TrineAmbient
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

/-- The original fixed-pair requirement on *every* full-chord fibre
of the actual unary quotient and its genuine one-level building. -/
def NativeOneLevelInteriorIdentity (D : NativeInterface.Geometry (form := form) L)
    (J : O → SmoothAlmostComplexStructure I M) (hU : UnaryComponentStable D J) (a b : O) : Prop :=
  ∀ (input output : D.Generators a b)
    (u : ℕ → D.Configurations ![a,b] (unaryInputs D a b input) output)
    (v : D.Configurations ![a,b] (unaryInputs D a b input) output),
    FullConverges D J ![a,b] (unaryInputs D a b input) output u
      (Quotient.mk _ (stripChainBuilding D J hU (N := 0) ![output,input] (singleLevel v))) ↔
    Tendsto (fun n ↦ moduliPoint D ![a,b] (unaryInputs D a b input) output (u n))
      atTop (𝓝 (moduliPoint D ![a,b] (unaryInputs D a b input) output v))

/-- Feed this exact fixed-pair identity into the original compactification
acceptance's classwise interior clause, with the already assembled
buildings. No claim about any of its other fields is made. -/
theorem NativeOneLevelInteriorIdentity.assembled_interior
    {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
    [Nonempty (FullBuilding D J)] {hU : UnaryComponentStable D J} {a b : O}
    (h : NativeOneLevelInteriorIdentity D J hU a b)
    (μ : ∀ a, DiscClass (L a) → ℤ)
    (stat : ∀ n (W : Fin (n + 1) → O)
      (x : ∀ i : Fin n, D.Generators (W i.castSucc) (W i.succ))
      (z : D.Generators (W 0) (W (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n W x z → FullBuilding D J)
    (input output : D.Generators a b) (B : NativeInterface.RelativeClass L)
    (seq : ℕ → D.OneDimensionalPolygons ![a,b] (unaryInputs D a b input) output B)
    (v : D.OneDimensionalPolygons ![a,b] (unaryInputs D a b input) output B) :
    nativeConv (assembledFaceBuildings D J μ hU stat) ![a,b] (unaryInputs D a b input)
      output B seq (Sum.inl v) ↔ Tendsto seq atTop (𝓝 v) :=
  nativeConv_assembled_interior_iff_tendsto hU stat (h input output) B seq v

variable {V E' : Type} [Fintype V] [Fintype E'] [DecidableEq E']
  (G : Graph V E') (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E' → Vec3} {ε : ℝ}
  {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}

local notation "stageD" => NativeRetainedUnaryGeometry.Stage.geometry
local notation "stageJ" => NativeRetainedUnaryGeometry.Stage.boundaryStructure
local notation "stageU" => NativeRetainedUnaryGeometry.Stage.componentStable
local notation "trineD" => NativeRetainedUnaryGeometry.Trine.geometry
local notation "trineJ" => NativeRetainedUnaryGeometry.Trine.boundaryStructure
local notation "trineU" => NativeRetainedUnaryGeometry.Trine.componentStable

/-- For the same chosen local-S datum and every original ordinary
P(s), including the empty stage, the exact interior/quotient identity
holds. No change of the retained parameter or member is made. -/
theorem native_oneLevel_interior_identity_of_retained_families
    (P : OrdinaryStageFamily G φ axes F aL) :
    NativeOneLevelInteriorIdentity (trineD F aL) trineJ (trineU F aL) false true ∧
    ∀ s, NativeOneLevelInteriorIdentity (stageD G φ P s) stageJ (stageU G φ P s) none (some s) :=
  ⟨trine_oneLevelFullConverges_iff_moduli_tendsto P.local_pos P.local_lt_pi F aL,
    fun s ↦ stage_oneLevelFullConverges_iff_moduli_tendsto G φ P s⟩

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.native_oneLevel_interior_identity_of_retained_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.native_oneLevel_interior_identity_of_retained_families

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.NativeOneLevelInteriorIdentity.assembled_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.NativeOneLevelInteriorIdentity.assembled_interior
