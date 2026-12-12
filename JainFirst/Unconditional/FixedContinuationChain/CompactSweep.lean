module

public import JainFirst.Unconditional.FixedContinuationChain.CompactAngles
public import JainFirst.Unconditional.FixedContinuationChain.CompactCorrection
public import JainFirst.Unconditional.FixedContinuationChain.FrameChange

/-! The vertical angle of the deformation to the geometric complex structure depends only on the common end. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationChain.Compact

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
open scoped Matrix.Norms.Elementwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open JainFirst.Pairwise JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

variable {D : Type} [Fintype D]
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Fibre" => (D → R²)
local notation "Target" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "ωD" => sphereProductForm D
local notation "hωD" => sphereProductForm_isSymplectic D
local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "face" d:max => (ite (d = true) chordFinish chordStart)
local notation "Endo" => (Fibre →L[ℝ] Fibre)


local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Gauges" => Bool → ℝ → Fibre ≃L[ℝ] Fibre
local notation "Ends" => Bool → Bool → Submodule ℝ Fibre
local notation "Planes" => Bool → ℝ → Submodule ℝ Fibre
local notation "edge" b:max => (ite (b = true) (1 : ℝ) 0)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance compactSweepFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Pairwise.TrineAmbient Pairwise.NativeSelectedStageChainFredholm
open Matrix Matrix.UnitaryGroup
variable {n : ℕ}



open Bundle CategoryTheory
open scoped TauCeti.ComplexManifold

local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)
local notation "V" => H (n+1)
local notation "RealV" => realSubspace (Fin (n+1))
local notation "CF" => V ≃L[ℂ] V
local notation "O" n:max => Matrix.unitaryGroup (Fin n) ℝ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Key" => (I → Target) × (ℝ → Fibre → Fibre)
local notation "Brane" => BraneData (sphereProductModel D) (D → UnitSphere)


open JainFirst.Unconditional.ContinuationActualIndex JainFirst.Unconditional.CrossBlock GraphTrace

namespace Measured

def Sweeps (m : Measured D n) (C : C(I,U (n+1))) (d : Bool) (α : ℝ) : Prop :=
  ∃ (E : Bool → I → CF) (hE : ∀ b, Continuous fun t ↦ (E b t : V →L[ℂ] V)),
    (∀ b t, trineMaslovFramePlane (E b t) =
      (m.correctedPlanes C d b).map (m.correction C (t,(face d,face b))).toLinearMap) ∧
    complexBoundaryAngle E hE = α

theorem Agrees.sweep_eq {m l : Measured D n} {C J : C(I,U (n+1))}
    {ref : Key → I → V → Fibre} (hm : m.Agrees C ref) (hl : l.Agrees J ref)
    {d j : Bool} (he : m.key d = l.key j)
    (B : Bool → Brane) (tm : m.SameTraces B) (tl : l.SameTraces B)
    {α β : ℝ} (ha : m.Sweeps C d α) (hb : l.Sweeps J j β) : α = β := by
  obtain ⟨A,hA,hAt,rfl⟩ := ha
  obtain ⟨F,hF,hFt,rfl⟩ := hb
  apply angle_of_same_planes
  intro b t
  change trineMaslovFramePlane (A b t) = trineMaslovFramePlane (F b t)
  rw [hAt,hFt,hm.planes_eq hl he B tm tl,hm.correction_eq hl he]

theorem common_sweep (B : Bool → Brane) (ref : Key → I → V → Fibre) :
    ∃ r : Key → ℝ, ∀ (m : Measured D n) (C : C(I,U (n+1))) d,
      m.SameTraces B → m.Agrees C ref → ∀ α, m.Sweeps C d α → α = r (m.key d) := by
  have hex (x : Key) : ∃ β : ℝ, ∀ (m : Measured D n) (C : C(I,U (n+1))) d,
      m.SameTraces B → m.Agrees C ref → m.key d = x → ∀ α, m.Sweeps C d α → α = β := by
    by_cases h : ∃ m : Measured D n, ∃ C d α,
        m.SameTraces B ∧ m.Agrees C ref ∧ m.key d = x ∧ m.Sweeps C d α
    · obtain ⟨m,C,d,α,tm,hm,rfl,ha⟩ := h
      exact ⟨α,fun _ _ _ tl hl he _ hb ↦ hl.sweep_eq hm he B tl tm hb ha⟩
    exact ⟨0,fun l J j tl hl he β hb ↦ False.elim (h ⟨l,J,j,β,tl,hl,he,hb⟩)⟩
  choose r hr using hex
  exact ⟨r,fun m C d tm hm ↦ hr _ m C d tm hm rfl⟩

end Measured

end JainFirst.Unconditional.FixedContinuationChain.Compact
