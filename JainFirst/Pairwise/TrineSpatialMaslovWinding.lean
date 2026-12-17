module

public import JainFirst.Pairwise.TrineSpatialMaslovCommonFrames
public import JainFirst.Pairwise.TrineSpatialMaslovPlaneReadout
public import JainFirst.Pairwise.TrineNativeDeterminantMaslov
public import JainFirst.LabelledSquareDenseMaslovEvaluation
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Pairwise.TrineNativeDeterminantMaslov
import all JainFirst.Pairwise.TrineSpatialMaslovBoundary

/-!
# The honest normalized boundary winding is the native trine Maslov integer

The complex structures used in the elliptic normalization and in the block
determinant section are not identified. The actual compatible round gauge
changes the real boundary columns continuously while fixing the relative
degree. Reading the changed columns in the actual extending round frames
then gives the literal reindexed block support tangents. The canonical
labelled Thom winding applies to exactly the signed pair of native strips.
-/

@[expose] public noncomputable section

open Bundle CategoryTheory Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TiltedTorus TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "P" => Fin 3 → UnitSphere
local notation "V" => Fin 3 → EuclideanSpace ℝ (Fin 2)
local notation "F" => Fin 3 → ℂ
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "K" => stripLabels (vertexTorus 0) trine
local notation "edge" d:max => (ite (d = true) chordFinish chordStart : ChordInterval)

variable {D : StripData trineProductForm} {a b : HamiltonianChord D globalTrine globalEquators}

/-- A native strip takes its two entire compact edges into the actual
ordered native brane supports. -/
theorem trineMaslovStripSupport (u : Strip D a b) (j : Bool) (t : I) :
    u.map (t, edge j) ∈ (trineArcBrane j).support := by
  rw [trineArcBrane_support]
  cases j
  · exact u.atLower t
  · exact u.atUpper t

/-- The actual ordered common chords imply equality of the whole compact
end faces, with left equal to output and right equal to input. -/
theorem trineMaslovStripFaces_eq (u v : Strip D a b) (d : Bool) (t : I) :
    u.map (edge d, t) = v.map (edge d, t) := by
  cases d
  · exact (u.atOutput t).trans (v.atOutput t).symm
  · exact (u.atInput t).trans (v.atInput t).symm

/-- Isotropy of the measured finite boundary plane extends to the two end
parameters because the actual frame columns are continuous. -/
theorem trineMaslovFramePlane_isotropic_of_finite
    (form : SymplecticForm H) (hform : ∀ x y, (inner ℂ x y).im = form x y)
    (A : I → H ≃L[ℂ] H)
    (hA : Continuous fun t ↦ (A t : H →L[ℂ] H))
    (hf : ∀ s : ℝ, form.IsIsotropic (trineMaslovFramePlane (A (stripParameter s))))
    (t : I) (x : H) (hx : x ∈ trineMaslovFramePlane (A t)) (y : H)
    (hy : y ∈ trineMaslovFramePlane (A t)) : form x y = 0 := by
  obtain ⟨x₀, hx, rfl⟩ := hx
  obtain ⟨y₀, hy, rfl⟩ := hy
  let k (t : I) := form (A t x₀) (A t y₀)
  have hc : Continuous k := by
    change Continuous fun t ↦ form (A t x₀) (A t y₀)
    simp only [← hform]
    exact Complex.continuous_im.comp ((hA.clm_apply continuous_const).inner
      (hA.clm_apply continuous_const))
  have hz (s : ℝ) : k (stripParameter s) = 0 := by
    apply (SymplecticForm.isIsotropic_iff.mp (hf s))
    · exact ⟨x₀, hx, rfl⟩
    · exact ⟨y₀, hy, rfl⟩
  exact congrFun (denseRange_stripParameter.equalizer hc continuous_const (funext hz)) t

variable (u v : Strip D a b)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (S : StripProductTransport (trineSpatialIndexedMap v.map))
  (A : ∀ q : Q, TangentSpace I₃ (u.map q) ≃L[ℝ] H)
  (B : ∀ q : Q, TangentSpace I₃ (v.map q) ≃L[ℝ] H)
  (hAc : Continuous fun q ↦ (A q).toContinuousLinearMap.comp (trineSpatialCenterFrame u.map T q).toContinuousLinearMap)
  (hBc : Continuous fun q ↦ (B q).toContinuousLinearMap.comp (trineSpatialCenterFrame v.map S q).toContinuousLinearMap)
  (form : SymplecticForm H) (hform : ∀ x y, (inner ℂ x y).im = form x y)
  (hAω : ∀ q x y, form (A q x) (A q y) = trineProductForm.eval₂ (u.map q) x y)
  (hBω : ∀ q x y, form (B q x) (B q y) = trineProductForm.eval₂ (v.map q) x y)
  (hAB : ∀ (d : Bool) (t : I) (x : Fibre), A (edge d, t) x = B (edge d, t) x)

local notation "U" => trineSpatialIndexedMap u.map
local notation "W" => trineSpatialIndexedMap v.map
local notation "GA" => trineMaslovRoundGauge u.map T A hAc form hform hAω
local notation "GB" => trineMaslovRoundGauge v.map S B hBc form hform hBω
local notation "Φ" => trineMaslovRoundComplexFrame u.map T A hAc form hform hAω
local notation "Ψ" => trineMaslovRoundComplexFrame v.map S B hBc form hform hBω
local notation "PL" => trineMaslovNormalizedPlanes u.map T A (trineMaslovStripSupport u)
local notation "QL" => trineMaslovNormalizedPlanes v.map S B (trineMaslovStripSupport v)

include hAc hBc hform hAω hBω hAB in
/-- The degree of any actual analytic boundary frames in the normalized
common-end coordinates is exactly the native closed determinant Maslov
integer. The premises identify only continuous frames, actual trace planes,
and the physical common end readouts, never the Fredholm index or its winding. -/
theorem trineMaslovBoundaryDegree_eq_nativeClosedDeterminantMaslov
    (E₀ E₁ : Bool → I → H ≃L[ℂ] H)
    (hE₀c : ∀ j, Continuous fun t ↦ (E₀ j t : H →L[ℂ] H))
    (hE₁c : ∀ j, Continuous fun t ↦ (E₁ j t : H →L[ℂ] H))
    (hE₀ : ∀ j s, trineMaslovFramePlane (E₀ j (stripParameter s)) = PL j s)
    (hE₁ : ∀ j s, trineMaslovFramePlane (E₁ j (stripParameter s)) = QL j s)
    (hEq : ∀ (d j : Bool), trineMaslovFramePlane (E₀ j (edge d)) = trineMaslovFramePlane (E₁ j (edge d)))
    (Γ : Path (1 : Circle) 1) (hΓ : ∀ s, Γ s = relativeComplexFramePhase E₀ E₁ s) :
    Circle.degree Γ = trineNativeClosedDeterminantMaslov (trineNativeClosedStripDifference u v) := by
  have hIsoU (j : Bool) (s : ℝ) : form.IsIsotropic (trineMaslovFramePlane (E₀ j (stripParameter s))) := by
    rw [hE₀]
    exact (trineMaslovNormalizedPlanes_lagrangian u.map T A (trineMaslovStripSupport u) form hAω j s).isIsotropic
  have hIsoV (j : Bool) (s : ℝ) : form.IsIsotropic (trineMaslovFramePlane (E₁ j (stripParameter s))) := by
    rw [hE₁]
    exact (trineMaslovNormalizedPlanes_lagrangian v.map S B (trineMaslovStripSupport v) form hBω j s).isIsotropic
  have hGaugeEnds (d : Bool) (z : I) (t : I) : GA (z, (edge d, t)) = GB (z, (edge d, t)) :=
    trineMaslovRoundGauge_eq u.map v.map A B T S hAc hBc form hform hAω hBω z
      (edge d, t) (edge d, t) (trineMaslovStripFaces_eq u v d t) (hAB d t)
  obtain ⟨E₂, E₃, Γ', hE₂, hE₃, hΓ', hDeg⟩ :=
    exists_trineMaslov_transportedFrameDegree form hform GA GB
      (continuous_trineMaslovRoundGauge u.map T A hAc form hform hAω)
      (continuous_trineMaslovRoundGauge v.map S B hBc form hform hBω)
      (trineMaslovRoundGauge_area u.map T A hAc form hform hAω)
      (trineMaslovRoundGauge_area v.map S B hBc form hform hBω)
      (trineMaslovRoundGauge_zero u.map T A hAc form hform hAω)
      (trineMaslovRoundGauge_zero v.map S B hBc form hform hBω)
      hGaugeEnds E₀ E₁ hE₀c hE₁c
      (fun j ↦ trineMaslovFramePlane_isotropic_of_finite form hform (E₀ j) (hE₀c j) (hIsoU j))
      (fun j ↦ trineMaslovFramePlane_isotropic_of_finite form hform (E₁ j) (hE₁c j) (hIsoV j))
      hEq Γ hΓ
  let e := trineMaslovComplexModel
  let R := (realSubspace (Fin 3)).map (e.toLinearMap.restrictScalars ℝ)
  have hR : IsComplexRealForm R := isComplexRealForm_map_modelEquiv e
    (isMaximalTotallyReal_realSubspace (n := Fin 3))
  let C₀ (j : Bool) (t : I) := complexFrameConjugate e (E₂ j t)
  let C₁ (j : Bool) (t : I) := complexFrameConjugate e (E₃ j t)
  obtain ⟨A', B', hA', hB', hPhase⟩ := exists_sameReference_complexBoundaryFrames
    (sphereProductComplexRealReference_isComplexRealForm (Fin 3)) hR C₀ C₁
  have hΓ'C (t : I) : Γ' t = relativeComplexFramePhase A' B' t :=
    (hΓ' t).trans ((congrFun (relativeComplexFramePhase_conjugate e E₂ E₃) t).symm.trans (hPhase t).symm)
  have hU (j : Bool) (t : I) : U (t, edge j) ∈ K (!j) :=
    (trineMaslovToIndexed_mem j _).mpr (trineMaslovStripSupport u j t)
  have hW (j : Bool) (t : I) : W (t, edge j) ∈ K (!j) :=
    (trineMaslovToIndexed_mem j _).mpr (trineMaslovStripSupport v j t)
  have hUW (d : Bool) (t : I) : U (edge d, t) = W (edge d, t) :=
    congrArg toPi (trineMaslovStripFaces_eq u v d t)
  let hΦ := continuous_trineMaslovRoundComplexFrame_totalSpace u.map T A hAc form hform hAω
  let hΨ := continuous_trineMaslovRoundComplexFrame_totalSpace v.map S B hBc form hform hBω
  have hEF (d : Bool) (t : I) :
      squaredDeterminantFrame blockComplexTangentCore U Φ hΦ (edge d, t) =
        squaredDeterminantFrame blockComplexTangentCore W Ψ hΨ (edge d, t) :=
    trineMaslovRoundDeterminantFrame_eq u.map v.map A B T S hAc hBc form hform hAω hBω
      (edge d, t) (edge d, t) (trineMaslovStripFaces_eq u v d t) (hAB d t)
  have hAP (j : Bool) (s : ℝ) :
      ((sphereProductComplexRealReference (Fin 3)).map
        ((A' j (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
        ((Φ (stripParameter s, edge j)).toLinearMap.restrictScalars ℝ) =
      trineMaslovBlockComplexPlane (!j) ⟨U (stripParameter s, edge j), hU j (stripParameter s)⟩ := by
    rw [hA']
    change ((R.map ((complexFrameConjugate e (E₂ j (stripParameter s))).toLinearMap.restrictScalars ℝ)).map
      ((Φ (stripParameter s, edge j)).toLinearMap.restrictScalars ℝ)) = _
    rw [complexFrameConjugate_plane]
    change ((trineMaslovFramePlane (E₂ j (stripParameter s))).map (e.toLinearMap.restrictScalars ℝ)).map
      ((Φ (stripParameter s, edge j)).toLinearMap.restrictScalars ℝ) = _
    rw [hE₂, hE₀]
    exact trineMaslovRoundComplexFrame_map_plane u.map T A (trineMaslovStripSupport u) hAc form hform hAω j s
  have hBP (j : Bool) (s : ℝ) :
      ((sphereProductComplexRealReference (Fin 3)).map
        ((B' j (stripParameter s)).toLinearMap.restrictScalars ℝ)).map
        ((Ψ (stripParameter s, edge j)).toLinearMap.restrictScalars ℝ) =
      trineMaslovBlockComplexPlane (!j) ⟨W (stripParameter s, edge j), hW j (stripParameter s)⟩ := by
    rw [hB']
    change ((R.map ((complexFrameConjugate e (E₃ j (stripParameter s))).toLinearMap.restrictScalars ℝ)).map
      ((Ψ (stripParameter s, edge j)).toLinearMap.restrictScalars ℝ)) = _
    rw [complexFrameConjugate_plane]
    change ((trineMaslovFramePlane (E₃ j (stripParameter s))).map (e.toLinearMap.restrictScalars ℝ)).map
      ((Ψ (stripParameter s, edge j)).toLinearMap.restrictScalars ℝ) = _
    rw [hE₃, hE₁]
    exact trineMaslovRoundComplexFrame_map_plane v.map S B (trineMaslovStripSupport v) hBc form hform hBω j s
  have hh := closedLabelledThomWinding_eq_relativeComplexFrameDegree_of_dense_planes
    (X := TopCat.of P) (ι := Bool) blockComplexTangentCore K (blockDeterminantSectionVector 0)
    trineMaslovBlockComplexPlane trineMaslovBlockComplexPlane_isRealForm
    (sphereProductComplexRealReference_isComplexRealForm (Fin 3)) trineMaslovBlockDeterminantSection_ray
    (continuous_blockDeterminantSectionVector 0) (blockDeterminantSectionVector_ne_zero 0)
    stripParameter denseRange_stripParameter true false U W (hU false) (hU true) (hW false) (hW true)
    (hUW false) (hUW true) Φ Ψ hΦ hΨ (hEF false) (hEF true) A' B' Γ' hΓ'C
    (hAP false) (hAP true) (hBP false) (hBP true)
  rw [hDeg, trineNativeClosedDeterminantMaslov_eq_blockSquare]
  exact hh.symm

end JainFirst.Pairwise.TrineAmbient
