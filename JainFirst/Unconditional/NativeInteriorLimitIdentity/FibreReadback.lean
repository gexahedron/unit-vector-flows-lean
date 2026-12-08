module

public import JainFirst.Unconditional.Gluing.CollarAcceptance
public import JainFirst.Unconditional.Extraction.FaceAssembly
public import JainFirst.Unconditional.Extraction.StripChainExtraction
import all JainFirst.Unconditional.Extraction.FaceAssembly
import all JainFirst.Unconditional.Extraction.InteriorBuildings
import all JainFirst.Unconditional.Extraction.Interface
import all JainFirst.Unconditional.Extraction.StripChain
import all JainFirst.Unconditional.Extraction.StripChainExtraction

/-! The genuine one-level equivalence gives the literal interior
conjunct of FibreConvergence for the existing assembled face buildings.
The argument preserves the class stratum by its two subtype topologies. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeInteriorLimitIdentity

open Floer Floer.UnaryStrip NativeInterface.V2
  JainFirst.Unconditional.Extraction JainFirst.Unconditional.Gluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}
  {a b : O} {input output : D.Generators a b}

local notation "X" => (![a,b] : Fin 2 → O)
local notation "x" => unaryInputs D a b input
local notation "U" => D.Configurations X x output

/-- The published interior building is literally the one-level chain
building of the original chosen representative. -/
theorem interiorBuilding_eq_singleLevel (hU : UnaryComponentStable D J) (q : D.Moduli X x output) :
    interiorBuilding D J hU Nat.one_pos q =
      Quotient.mk _ (stripChainBuilding D J hU (N := 0) ![output,input]
        (singleLevel (orbitRep D q))) := by
  have hData : interiorData D J q =
      stripChainData D J (N := 0) ![output,input] (singleLevel (orbitRep D q)) := by
    unfold interiorData stripChainData
    have hc : (fun _ : Fin 1 ↦ configComponent D J (orbitRep D q)) =
        fun i ↦ configComponent D J (singleLevel (orbitRep D q) i) := by
      funext i
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      rfl
    have hp : (Fin.elim0 : Fin 0 → Fin 1) = fun e ↦ e.castSucc :=
      funext fun e ↦ e.elim0
    have hl : (Fin.elim0 : Fin 0 → BuildingLink) = fun _ ↦ .breaking 1 0 :=
      funext fun e ↦ e.elim0
    rw [hc,hp,hl]
  exact congrArg (Quotient.mk _) (Subtype.ext hData)

/-- The existing `FibreConvergence` interior field, on the exact
original class stratum and assembled buildings. The stationary-face
assignment never enters this interior statement. -/
theorem nativeConv_assembled_interior_iff_tendsto [Nonempty (FullBuilding D J)]
    (hU : UnaryComponentStable D J)
    (stat : ∀ n (W : Fin (n + 1) → O)
      (c : ∀ i : Fin n, D.Generators (W i.castSucc) (W i.succ))
      (z : D.Generators (W 0) (W (Fin.last n))),
      Floer.V2.StationaryBubbles D J μ n W c z → FullBuilding D J)
    (hOne : ∀ (u : ℕ → U) (v : U),
      FullConverges D J X x output u
        (Quotient.mk _ (stripChainBuilding D J hU (N := 0) ![output,input] (singleLevel v))) ↔
      Tendsto (fun n ↦ moduliPoint D X x output (u n)) atTop
        (𝓝 (moduliPoint D X x output v)))
    (B : NativeInterface.RelativeClass L)
    (seq : ℕ → D.OneDimensionalPolygons X x output B)
    (v : D.OneDimensionalPolygons X x output B) :
    nativeConv (assembledFaceBuildings D J μ hU stat) X x output B seq (Sum.inl v) ↔
      Tendsto seq atTop (𝓝 v) := by
  have hBuilding :
      (assembledFaceBuildings D J μ hU stat).toFull 1 X x output B (Sum.inl v) =
        Quotient.mk _ (stripChainBuilding D J hU (N := 0) ![output,input]
          (singleLevel (orbitRep D v.val.val))) := by
    unfold FaceBuildings.toFull assembledFaceBuildings
    change interiorMap D J hU 1 X x output B v = _
    rw [interiorMap_of_pos D J hU Nat.one_pos v, interiorBuilding_eq_singleLevel]
  have hSubtype : Tendsto seq atTop (𝓝 v) ↔
      Tendsto (fun n ↦ (seq n).val.val) atTop (𝓝 v.val.val) := by
    rw [tendsto_subtype_rng, tendsto_subtype_rng]
  unfold nativeConv
  rw [hBuilding, hSubtype]
  constructor
  · rintro ⟨u,hL,h⟩
    have hd := (hOne u (orbitRep D v.val.val)).1 h
    rw [moduliPoint_orbitRep] at hd
    exact hd.congr hL
  · intro h
    let u (n : ℕ) := orbitRep D (seq n).val.val
    have hL (n : ℕ) : moduliPoint D X x output (u n) = (seq n).val.val :=
      moduliPoint_orbitRep D _
    refine ⟨u,hL,(hOne u (orbitRep D v.val.val)).2 ?_⟩
    rw [moduliPoint_orbitRep]
    exact h.congr fun n ↦ (hL n).symm

end JainFirst.Unconditional.NativeInteriorLimitIdentity

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.interiorBuilding_eq_singleLevel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.interiorBuilding_eq_singleLevel

/-- info: 'JainFirst.Unconditional.NativeInteriorLimitIdentity.nativeConv_assembled_interior_iff_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorLimitIdentity.nativeConv_assembled_interior_iff_tendsto
