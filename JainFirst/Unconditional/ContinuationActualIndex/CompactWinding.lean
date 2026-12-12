module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactPhysicalPlane
public import JainFirst.Unconditional.ContinuationActualIndex.CompactAligned

/-! Evaluate the degree on the signed square difference of the original strips for every representative of the retained determinant rays. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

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

variable {u v : C(ChordInterval × ChordInterval,D → UnitSphere)}
  (T : StripProductTransport u) (S : StripProductTransport v)

open Native.Slice.Block (stripConstantPrincipal)
open Pairwise.NativeCylindricalSelectedComparison
open scoped unitInterval
local notation "tail" b => (ite (b = true) (atTop : Filter ℝ) atBot)
local notation "Model" n:max => EuclideanSpace ℂ (Fin (n+1))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct


open Bundle Pairwise.TrineAmbient
open scoped TauCeti.ComplexManifold
local notation "FC" => (D → ℂ)
local notation "Core" => sphereProductComplexTangentCore D
variable {n : ℕ}


private theorem denseRange_stripParameter : DenseRange stripParameter := by
  have hc : IsPreconnected (closure (range stripParameter)) :=
    (isPreconnected_range continuous_stripParameter).closure
  have h₀ : chordStart ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atBot
      (Eventually.of_forall fun s ↦ mem_range_self s)
  have h₁ : chordFinish ∈ closure (range stripParameter) :=
    mem_closure_of_tendsto stripParameter_tendsto_atTop
      (Eventually.of_forall fun s ↦ mem_range_self s)
  intro r
  exact hc.Icc_subset h₀ h₁ ⟨r.property.1, r.property.2⟩


variable {ι : Type} (L : ι → Set (D → UnitSphere))
  (B : ι → BraneData (sphereProductModel D) (D → UnitSphere))
  (hB : ∀ i, (B i).Valid (sphereProductForm_isSymplectic D).isNondegenerate)
  (hL : ∀ i, (B i).support = L i)
local notation "Det" => squaredDeterminantCore (sphereProductComplexTangentCore D)


def plane (i : ι) (x : L i) : Submodule ℝ FC :=
  sphereProductBraneComplexTangentPlane (B i) ⟨x.val,(hL i).symm ▸ x.property⟩

include hB in
theorem plane_real (i : ι) (x : L i) : IsComplexRealForm (plane L B hL i x) :=
  sphereProductBraneComplexTangentPlane_isComplexRealForm _ (hB i) _

def Boundaries (P : Planes) (a b : ι)
    (hu₀ : ∀ t, u (t,chordStart) ∈ L a) (hu₁ : ∀ t, u (t,chordFinish) ∈ L b) : Prop :=
  Geometric T P false (B a) (fun t ↦ (hL a).symm ▸ hu₀ t) ∧
  Geometric T P true (B b) (fun t ↦ (hL b).symm ▸ hu₁ t)

theorem signed_winding
    (sec : ι → ∀ x : Target, (Det).Fiber x)
    (hsec : ∀ j, Continuous fun x ↦ (⟨x,sec j x⟩ : (Det).TotalSpace))
    (hray : ∀ j (x : L j), sec j x.val ∈
      determinantSquareRay (sphereProductComplexRealReference_isComplexRealForm D)
        (plane_real L B hB hL j x))
    (a b : ι) (hu₀ : ∀ t, u (t,chordStart) ∈ L a) (hu₁ : ∀ t, u (t,chordFinish) ∈ L b)
    (hv₀ : ∀ t, v (t,chordStart) ∈ L a) (hv₁ : ∀ t, v (t,chordFinish) ∈ L b)
    (hface : ∀ (d : Bool) (t : ChordInterval), u (face d,t) = v (face d,t))
    (P R : Planes) (hP : Boundaries T L B hL P a b hu₀ hu₁)
    (hR : Boundaries S L B hL R a b hv₀ hv₁)
    (X Y : Square → H n ≃L[ℝ] Fibre) (E F : Bool → ChordInterval → H n ≃L[ℂ] H n)
    (hX : Reads u X P E) (hY : Reads v Y R F)
    (h : ∀ d t x, (T.tangentFromModel (face d,t) (X (face d,t) x) : Fibre) =
      (S.tangentFromModel (face d,t) (Y (face d,t) x) : Fibre))
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ t, Γ t = relativeComplexFramePhase E F t) :
    Circle.degree Γ = closedLabelledThomWinding (X := TopCat.of Target) L Det sec hsec
      (fun i x ↦ ne_zero_of_mem_determinantSquareRay (hray i x))
      (closedSignedSquareDifference (X := TopCat.of Target) L a b u v hu₀ hu₁ hv₀ hv₁ (hface false) (hface true)) := by
  let e := (X (chordStart,chordStart)).symm
  let c : H n ≃L[ℂ] FC :=
    modelComplexReadout e (inverse_complex hX (chordStart,chordStart))
  let D₀ := (realSubspace (Fin n)).map (c.toLinearMap.restrictScalars ℝ)
  have hD₀ : IsComplexRealForm D₀ :=
    isComplexRealForm_map_modelEquiv c (isMaximalTotallyReal_realSubspace (n := Fin n))
  let A (i : Bool) (t : ChordInterval) := complexFrameConjugate c (E i t)
  let A' (i : Bool) (t : ChordInterval) := complexFrameConjugate c (F i t)
  obtain ⟨E',F',he,hf,hphase⟩ := exists_sameReference_complexBoundaryFrames
    (sphereProductComplexRealReference_isComplexRealForm D) hD₀ A A'
  have hg (t : ChordInterval) : Γ t = relativeComplexFramePhase E' F' t :=
    (hΓ t).trans ((congrFun (relativeComplexFramePhase_conjugate c E F) t).symm.trans (hphase t).symm)
  exact (closedLabelledThomWinding_eq_relativeComplexFrameDegree_of_dense_planes
    (X := TopCat.of Target) (ι := ι) Core L sec (plane L B hL) (plane_real L B hB hL)
    (sphereProductComplexRealReference_isComplexRealForm D) hray hsec
    (fun i x ↦ ne_zero_of_mem_determinantSquareRay (hray i x))
    stripParameter denseRange_stripParameter a b u v hu₀ hu₁ hv₀ hv₁ (hface false) (hface true)
    (physical T c hX) (physical S c hY) (continuous_physical T c hX) (continuous_physical S c hY)
    (fun t ↦ determinant_same T S c hX hY _ (hface false t) (h false t))
    (fun t ↦ determinant_same T S c hX hY _ (hface true t) (h true t))
    E' F' Γ hg
    (reference_plane T c hX false (B a) (hB a) _ hP.1 E' he)
    (reference_plane T c hX true (B b) (hB b) _ hP.2 E' he)
    (reference_plane S c hY false (B a) (hB a) _ hR.1 F' hf)
    (reference_plane S c hY true (B b) (hB b) _ hR.2 F' hf)).symm


end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
