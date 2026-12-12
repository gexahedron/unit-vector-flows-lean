module

public import JainFirst.Unconditional.FixedContinuationChain.Reading
public import JainFirst.Unconditional.ContinuationActualIndex.RetainedMovingKPairedRoundEnds

/-! One physical chord and one clock identify the normalized end planes
on either side of any level, even when the two strips use different
longitudinal clocks. The unitary comparison commutes with the shear. -/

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

local instance physicalEndRank : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance physicalEndAnalytic : IsManifold (𝓡 2) ω UnitSphere :=
  EuclideanSpace.instIsManifoldSphere (n := 2) (E := Vec3)
local instance physicalEndSmooth : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le («I» := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
attribute [local instance] complexEuclideanRealInnerProduct
local instance physicalEndFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
variable {R : ℝ} {hR : 0 < R} {n : ℕ}
local notation "Key" => ℝ × (I → Target)
local notation "V" => H (n+1)
local notation "Brane" => BraneData Model Target

variable (W : NativeCylindricalTestWindow hR)

def endGain (x : Key) : ℝ :=
  x.1 * selectedPlanarProfileDerivative W
    (planarGaugeMotion W (-x.1) (x.2 chordStart)).1.1

def shifted (low high : Brane) (x : Key) (b : Bool) : Brane :=
  if b = true then high.continuationGaugeImage
    (planarGaugeDiffeomorph W ((1-(chordFinish : ℝ))*x.1))
  else low.continuationGaugeImage
    (planarGaugeDiffeomorph W ((1-(chordStart : ℝ))*x.1))

def atCorner (x : Key) : Target :=
  planarGaugeMotion W (-((1-(chordStart : ℝ))*x.1)) (x.2 chordStart)

def fromCorner (x : Key) (y : Target) (w : Fibre) : Fibre :=
  mfderiv Model Model (planarGaugeMotion W ((1-(chordStart : ℝ))*x.1)) y w

def Reads (low high : Brane) (x : Key) (T : EndReading D n) : Prop :=
  T.gain = endGain W x ∧
  ∃ (v : C(Square,Target)) (F : CobordismFixedBoundaryAmbientFrame incl v)
    (q : Square) (a : V ≃L[ℂ] Raw),
    v q = atCorner W x ∧
    mixedStageCobordismRelativeRoundReadout D F
      (T.coords.trans (mixedStageCobordismRelativeEndpointRealReadout D a)) ∧
    (∀ y z, (inner ℂ (T.coords y) (T.coords z)).im =
      (ωE).eval₂ (v q) (F.frame q y) (F.frame q z)) ∧
    (∀ s w, (F.frame q (continuationIndexFibreShear s w) : Fibre) =
      continuationIndexFibreShear s (F.frame q w)) ∧
    ∀ b w, T.coords w ∈ T.plane b ↔ (shifted W low high x b).TangentAt
      (x.2 chordStart) (fromCorner W x (v q) (F.frame q w))

theorem reads_related (low high : Brane) (x : Key) (T S : EndReading D n)
    (ht : Reads W low high x T) (hs : Reads W low high x S) : T.Related S := by
  obtain ⟨hg,v,F,q,a,hv,hF,hA,hShear,hQ⟩ := ht
  obtain ⟨hg',u,G,r,b,hu,hG,hB,hShear',hQ'⟩ := hs
  have he : v q = u r := hv.trans hu.symm
  let C := mixedStageCobordismRelativeRealComparison D F G q r
  have hC (w : Fibre) : (G.frame r (C w) : Fibre) = F.frame q w :=
    mixedStageCobordismRelativeRealComparison_apply D F G q r w
  obtain ⟨Z,hZ⟩ := exists_mixedStageCobordismRelativeUnitaryComparison D F G q r
    T.coords S.coords a b hF hG he (ωE) hA hB
  have hComm (s : ℝ) (w : Fibre) :
      C (continuationIndexFibreShear s w) = continuationIndexFibreShear s (C w) := by
    apply (G.frame r).injective
    calc
      _ = F.frame q (continuationIndexFibreShear s w) := hC _
      _ = continuationIndexFibreShear s (F.frame q w) := hShear s w
      _ = continuationIndexFibreShear s (G.frame r (C w)) :=
        congrArg (continuationIndexFibreShear s) (hC w).symm
      _ = _ := (hShear' s (C w)).symm
  have hJ (z : V) : stripUnitaryComplexFrame Z z =
      S.coords (C (T.coords.symm z)) := by
    obtain ⟨w,rfl⟩ := T.coords.surjective z
    rw [T.coords.symm_apply_apply]
    exact hZ w
  have hm (j : Bool) (z : V) : z ∈ T.plane j ↔ stripUnitaryComplexFrame Z z ∈ S.plane j := by
    obtain ⟨w,rfl⟩ := T.coords.surjective z
    rw [hJ,T.coords.symm_apply_apply,hQ,hQ']
    have hh := congrArg₂ (fromCorner W x) he.symm (hC w)
    rw [hh]
  refine ⟨hg.trans hg'.symm,Z,C,hComm,hZ,?_⟩
  intro j
  apply Submodule.ext
  intro z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (hm j w).mp hw
  · intro hz
    obtain ⟨w,rfl⟩ := (stripUnitaryComplexFrame Z).surjective z
    exact ⟨w,(hm j w).mpr hz,rfl⟩

end JainFirst.Unconditional.FixedContinuationChain
