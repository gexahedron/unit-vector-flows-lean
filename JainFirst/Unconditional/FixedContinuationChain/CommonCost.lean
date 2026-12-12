module

public import JainFirst.Unconditional.FixedContinuationChain.PhysicalEnd
public import JainFirst.Unconditional.FixedContinuationChain.MeasuredAngle

/-! Choose the numerical correction once on physical paths with their
clock value. It is valid simultaneously for either end of every level. -/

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

local instance commonCostRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance commonCostAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance commonCostSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
attribute [local instance] complexEuclideanRealInnerProduct
local instance commonCostFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {R : ℝ} {hR : 0 < R} {n : ℕ}
local notation "Key" => ℝ × (I → Target)
local notation "V" => H (n+1)
local notation "Brane" => BraneData Model Target

variable (W : NativeCylindricalTestWindow hR)

def CommonCost (low high : Brane) (c : Key → ℝ) : Prop :=
  ∀ (m : ℕ), m + 1 = Module.finrank ℂ Raw →
  ∀ (x : Key) (T : EndReading D m), Reads W low high x T →
  ∃ (q : Fin (m+1) → ℝ) (r : ℝ), T.HasAngles q ∧ (∀ α, T.Sweeps α → α = r) ∧
    c x = modal q + r

theorem exists_common_cost (low high : Brane) : ∃ c, CommonCost W low high c := by
  let m := Module.finrank ℂ Raw - 1
  let R : Key → EndReading D m → Prop := Reads W low high
  have he (x : Key) (T S : EndReading D m) : R x T → R x S → T.Related S :=
    reads_related W low high x T S
  obtain ⟨q,hq⟩ := EndReading.common_angles R he
  obtain ⟨r,hr⟩ := EndReading.common_sweep R he
  refine ⟨fun x ↦ modal (q x) + r x,?_⟩
  intro m' hm
  have hh : m' = m := by unfold m; omega
  subst m'
  intro x T h
  exact ⟨q x,r x,hq x T h,fun α ↦ hr x T α h,rfl⟩

theorem end_reading (low high : Brane) (x : Key) (T : EndReading D n)
    (v : C(Square,Target)) (F : CobordismFixedBoundaryAmbientFrame incl v)
    (q : Square) (a : V ≃L[ℂ] Raw) (e : Fibre ≃L[ℝ] V)
    (hTe : T.coords = e) (hTg : T.gain = endGain W x)
    (Q : Bool → Submodule ℝ Fibre) (hQ : ∀ b, T.plane b = (Q b).map e.toLinearMap)
    (hv : v q = atCorner W x)
    (hR : mixedStageCobordismRelativeRoundReadout D F
      (e.trans (mixedStageCobordismRelativeEndpointRealReadout D a)))
    (hA : ∀ y z, (inner ℂ (e y) (e z)).im = (ωE).eval₂ (v q) (F.frame q y) (F.frame q z))
    (hS : ∀ s w, (F.frame q (continuationIndexFibreShear s w) : Fibre) =
      continuationIndexFibreShear s (F.frame q w))
    (hTr : ∀ b w, w ∈ Q b ↔ (shifted W low high x b).TangentAt
      (x.2 chordStart) (fromCorner W x (v q) (F.frame q w))) :
    Reads W low high x T := by
  unfold Reads
  rw [hTe]
  refine ⟨hTg,v,F,q,a,hv,hR,hA,hS,?_⟩
  intro b w
  rw [hQ,← hTr]
  constructor
  · rintro ⟨y,hy,he⟩
    exact e.injective he ▸ hy
  · exact fun h ↦ ⟨w,h,rfl⟩

end JainFirst.Unconditional.FixedContinuationChain
