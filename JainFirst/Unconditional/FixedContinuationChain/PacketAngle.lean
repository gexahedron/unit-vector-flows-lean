module

public import JainFirst.Unconditional.FixedContinuationChain.MeasuredAngle
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKFixedMeasuredRoundIndex
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHNormalizedAnalyticPacket

/-! Apply the measured index calculation to one retained operator. The
normalized trace is used only for the round end model. The resulting
frames span the original restored planes. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped unitInterval ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain

open JainFirst.Pairwise JainFirst.Pairwise.NativeCylindricalSelectedComparison
open JainFirst.Unconditional.ContinuationActualIndex

open Floer Floer.V4 GraphTrace NativeInterface.V2
open Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Raw" => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Model" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "Square" => ChordInterval × ChordInterval
local notation "face" d:max => ite (d = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "ωE" => NativeCylindricalEdgeFirst.edgeForm D
local notation "H" n:max => EuclideanSpace ℂ (Fin n)

local instance packetAngleRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance packetAngleAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance packetAngleSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
attribute [local instance] complexEuclideanRealInnerProduct
local instance packetAngleFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {R : ℝ} {hR : 0 < R} {n : ℕ}
local notation "Key" => ℝ × (I → Target)
local notation "V" => H (n+1)
local notation "Brane" => BraneData Model Target

open JainFirst.Native.Slice.Block (stripConstantPrincipal)
open JainFirst.Unconditional.CrossBlock
local notation "RealV" => realSubspace (Fin (n+1))

theorem packet_angle
    (δ : ℝ) (P : Bool → ℝ → Submodule ℝ Fibre) (Q : Bool → Bool → Submodule ℝ Fibre)
    (gain : Bool → ℝ) (p : Target) (hω : (ωE).IsNondegenerate)
    (J Jround : AlmostComplexStructure Fibre)
    (L : StripW1p δ P 4 →L[ℝ] StripLp (E := Fibre) 4)
    (a : FiniteHNormalizedAnalyticPacket δ P Q gain (hω.symplecticFormAt p) J L)
    (hRound : (hω.symplecticFormAt p).Compatible Jround)
    (e : Fibre ≃L[ℝ] V) (Ω : SymplecticForm V)
    (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
    (hComp : Ω.Compatible (AlmostComplexStructure.ofComplexModule V))
    (hArea : ∀ x y, Ω (e x) (e y) = hω.symplecticFormAt p x y)
    (hI : ∀ x, e (Jround x) = Complex.I • e x) :
    let Qn := continuationIndexNormalizedEndPlanes Q gain
    ∃ T : Bool → EndReading D n, (∀ d, (T d).coords = e) ∧ (∀ d, (T d).gain = gain d) ∧
      (∀ d b, (T d).plane b = (Qn d b).map e.toLinearMap) ∧
      ∀ (q : Bool → Fin (n+1) → ℝ), (∀ d, (T d).HasAngles (q d)) →
      ∀ (r : Bool → ℝ), (∀ d α, (T d).Sweeps α → α = r d) →
      ∃ (B : Bool → I → V ≃L[ℂ] V)
        (hB : ∀ b, Continuous fun t ↦ (B b t : V →L[ℂ] V)),
        (∀ b s, (RealV).map ((B b (stripParameter s)).toLinearMap.restrictScalars ℝ) =
          (P b s).map e.toLinearMap) ∧
        (L.index : ℝ) * (2 * Real.pi) = complexBoundaryAngle B hB +
          (modal (q false) + r false) - (modal (q true) + r true) := by
  intro Qn
  let N := continuationIndexNormalizedPlanes P (gain false) (gain true)
  let N' (b : Bool) (s : ℝ) := (N b s).map e.toLinearMap
  let Qm (d b : Bool) := (Qn d b).map e.toLinearMap
  have hh : (∀ d b, Ω.IsLagrangian (Qm d b)) ∧
      (∀ d, Disjoint (Qm d false) (Qm d true)) ∧
      Nonempty (StripEuclideanEndModel Ω 0 N' Qm) ∧ L.IsFredholm ∧
      L.index = (stripConstantPrincipal (stripEuclideanPrincipal (n+1)) 0 N' 4).index :=
    retainedMovingK_pairedFixedMeasuredRound_index (D := D) (n := n) δ (fun _ ↦ P) (fun _ ↦ L)
      (fun _ ↦ Q) gain (fun _ ↦ hω.symplecticFormAt p) (fun _ ↦ J) (fun _ ↦ Jround)
      (fun _ ↦ a.compatible) (fun _ ↦ hRound) (fun _ ↦ e) Ω (fun _ ↦ hArea) (fun _ ↦ hI)
      (fun _ ↦ a.r) (fun _ ↦ a.r_pos) (fun _ ↦ a.Y) (fun _ ↦ a.YE)
      (fun _ ↦ a.Y_idem) (fun _ ↦ a.YE_idem) (fun _ ↦ a.Y_smooth) (fun _ ↦ a.Y_rate)
      (fun _ ↦ a.lag) (fun _ ↦ a.endLag) (fun _ ↦ a.endDisjoint)
      (fun _ ↦ a.Y_range) (fun _ ↦ a.YE_range)
      (fun _ ↦ ⟨a.fredholm,a.modelFredholm,a.index_eq⟩) false
  obtain ⟨hl,hd,⟨M⟩,_,hi⟩ := hh
  let T (d : Bool) : EndReading D n := ⟨e,gain d,Qm d,Ω,hΩ,hl d,hd d⟩
  have hRaw (b : Bool) (s : ℝ) : (N b s).map
      (continuationIndexSplicedShear (gain false) (gain true) (s,(face b : ℝ))).toLinearMap =
      P b s := by
    cases b
    · exact a.restore false s
    · exact a.restore true s
  have he (x y : Fibre) : Ω (e x) (e y) = (ωE).eval₂ p x y := by
    rw [hArea,SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  refine ⟨T,fun _ ↦ rfl,fun _ ↦ rfl,fun _ _ ↦ rfl,?_⟩
  intro q hq r hr
  exact measured_angle Ω e p hΩ hComp he gain P N hRaw T
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) M q hq r hr L.index hi

end JainFirst.Unconditional.FixedContinuationChain
