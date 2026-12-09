module

public import JainFirst.Pairwise.TrineSpatialHeightAbsoluteParity
import all JainFirst.Pairwise.TrineSpatialHeightBoundaryIndex
import all JainFirst.Pairwise.TrineSpatialHeightCommonWeight
import all JainFirst.Pairwise.TrineSpatialSectionHeightFredholm
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips

/-!
# Native first-height index-parity acceptance

The four chord degrees agree with the actual full-state Cauchy--Riemann
index of every native strip, at one common positive interval of growing
weights. The derivative is Fredholm and belongs to a realized nonlinear
section at the literal physical strip. Nonstationary regularity is not
assumed or asserted here.
-/

public noncomputable section

open Complex Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface NativeInterface.V2 Native.Slice.Block Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "J₀" => triangleProductStructure
local notation "B" => trineArcBrane
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}

/-- The actual four-chord grading: equal endpoint bits have degree zero. -/
def trineHeightChordDegree (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (c : HamiltonianChord D globalTrine globalEquators) : ZMod 2 :=
  let k := (prescribedHeightChordEquiv D ε hH hε hπ).symm c
  if k.1 = k.2 then 0 else 1

/-- Its values on the four prescribed physical chords are literal. -/
theorem trineHeightChordDegree_prescribed (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (other input : Bool) :
    trineHeightChordDegree ε hε hπ hH (prescribedHeightChord D ε hH other input) =
      if other = input then 0 else 1 := by
  let e := prescribedHeightChordEquiv D ε hH hε hπ
  change (if (e.symm (e (other,input))).1 = (e.symm (e (other,input))).2 then (0 : ZMod 2) else 1) = _
  rw [e.symm_apply_apply]

/-- The actual nonlinear native chart, its Fredholm derivative, and the
absolute four-chord parity exist at every physical height strip. The weight
interval is selected before the entire strip family. -/
theorem exists_prescribedHeight_uniform_absoluteParity
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      ∀ (input output : HamiltonianChord D globalTrine globalEquators) (u : Strip D input output),
      ∃ c : StripSectionChart D input output 4 δ,
        c.SectionRealized D input output (B false) (B true) ∧
        0 ∈ c.core ∧ c.map 0 = u.map ∧ c.sectionMap 0 = 0 ∧
        HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 ∧
        (fderiv ℝ c.sectionMap 0).IsFredholm ∧
        ((fderiv ℝ c.sectionMap 0).index : ZMod 2) =
          trineHeightChordDegree ε hε hπ hH input - trineHeightChordDegree ε hε hπ hH output := by
  obtain ⟨κ,hκ,hSections⟩ := exists_trineSpatial_height_uniform_actualSectionBoundaryIndex ε hε hπ hH hRound
  refine ⟨κ,hκ,fun δ hδ hδκ input output u ↦ ?_⟩
  obtain ⟨T,R,index,hIndex,hBoundary⟩ := hSections input output u δ hδ hδκ
  have hParity := hBoundary.absoluteParity R ε hε hπ hH
    (trineHeightEndLabels_apply ε hε hπ hH input output)
  obtain ⟨background,S,U,hU,hG,hF,_,_,_,hMap,_,hReal,hDer,hFred,hI⟩ := hIndex
  let g := trineSpatialResidualPrincipal u.map D
  let f := trineSpatialResidualZeroth u.map D
  let c := S.spatialSectionChart background U hU g f hG hF D input output
  refine ⟨c,hReal,S.zero_mem_core,hMap,
    S.spatialSection_zero background U hU g f hG hF,hDer.differentiableAt.hasFDerivAt,?_,?_⟩
  · rwa [hDer.fderiv]
  · rw [hDer.fderiv,hI]
    simpa only [trineHeightChordDegree,trineHeightEndLabels,Bool.false_eq_true,↓reduceIte] using hParity

/-- The exact native acceptance contract is fulfilled for the four physical
height degrees, at every sufficiently small common positive weight. -/
theorem exists_prescribedHeight_indexParityAcceptance
    (ε : ℝ) (hε : 0 < ε) (hπ : ε < Real.pi)
    (hH : ∀ t p, D.hamiltonian (t,p) = firstSphereHeightHamiltonian ε p)
    (hRound : ∀ (k : Bool × Bool), ∃ U₀ : Set TrineProduct, IsOpen U₀ ∧
      globalArcEndPoint k.1 k.2 ∈ U₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U₀, ∀ w : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t,p) w = J₀ p w) :
    ∃ κ > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < κ →
      PairIndexParityAcceptance D (B false) (B true) 4 δ (trineHeightChordDegree ε hε hπ hH) := by
  obtain ⟨κ,hκ,h⟩ := exists_prescribedHeight_uniform_absoluteParity ε hε hπ hH hRound
  refine ⟨κ,hκ,fun δ hδ hδκ input output u ↦ ?_⟩
  obtain ⟨c,hReal,hCore,hMap,hZero,_,_,hIndex⟩ := h δ hδ hδκ input output u
  exact ⟨c,hReal,0,hCore,hMap,hZero,hIndex⟩

end JainFirst.Pairwise.TrineAmbient
