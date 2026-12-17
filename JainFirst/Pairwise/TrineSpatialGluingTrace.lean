module

public import JainFirst.Pairwise.TrineSpatialGluingReadout
public import JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Actual boundary planes of the finite physical chord readout

Differentiating a genuine nonlinear boundary-preserving fibre maps the
native trace plane into the common chart plane. Invertibility and the
actual equal dimensions then give equality, including the inverse image
needed to preserve the nonlinear boundary during splicing.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivative of a local nonlinear plane-preserving map preserves
that plane. The proof takes limits of actual difference quotients. -/
theorem mapsTo_derivative_plane_of_fibre
    (F : E → E) (D : E →L[ℝ] E) (hD : HasFDerivAt F D 0)
    (P Q : Submodule ℝ E) {r : ℝ} (hr : 0 < r)
    (hMap : ∀ x ∈ P, x ∈ ball (0 : E) r → F x ∈ Q) : MapsTo D P Q := by
  intro v hv
  have hline : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hD₀ : HasFDerivAt F D ((0 : ℝ) • v) := by simpa only [zero_smul] using hD
  have hcurve : HasDerivAt (fun t : ℝ ↦ F (t • v)) (D v) 0 :=
    hD₀.comp_hasDerivAt (0 : ℝ) hline
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, t • v ∈ ball (0 : E) r := by
    have h : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 (0 : E)) := by
      simpa only [zero_smul] using hline.continuousAt.tendsto
    exact h.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
  apply Q.isClosed_of_finiteDimensional.mem_of_tendsto hcurve.tendsto_slope_zero
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [zero_add, zero_smul]
  exact Q.smul_mem t⁻¹ (Q.sub_mem (hMap _ (P.smul_mem t hv) ht)
    (hMap 0 P.zero_mem (mem_ball_self hr)))

/-- Equal-dimensional physical boundary planes are identified exactly by
an invertible derivative of a local boundary-preserving fibre map. -/
theorem derivative_mem_plane_iff_of_fibre
    (F : E → E) (D : E →L[ℝ] E) (hD : HasFDerivAt F D 0)
    (P Q : Submodule ℝ E) {r : ℝ} (hr : 0 < r)
    (hMap : ∀ x ∈ P, x ∈ ball (0 : E) r → F x ∈ Q)
    (hI : D.IsInvertible) (hdim : Module.finrank ℝ P = Module.finrank ℝ Q) :
    ∀ x : E, D x ∈ Q ↔ x ∈ P := by
  have hSub : P.map D.toLinearMap ≤ Q := by
    rintro _ ⟨x, hx, rfl⟩
    exact mapsTo_derivative_plane_of_fibre F D hD P Q hr hMap hx
  obtain ⟨e, he⟩ := hI
  have hRank : Module.finrank ℝ (P.map D.toLinearMap) = Module.finrank ℝ P := by
    rw [← he]
    exact LinearEquiv.finrank_map_eq e.toLinearEquiv P
  have hEq : P.map D.toLinearMap = Q :=
    Submodule.eq_of_le_of_finrank_le hSub (by rw [hRank, hdim])
  intro x
  rw [← hEq]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hinj : Injective D := by rw [← he]; exact e.injective
    exact (hinj hxy) ▸ hy
  · exact fun hx ↦ ⟨x, hx, rfl⟩

end JainFirst.Pairwise.TrineGluing

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "time" b => (ite (b = true) (1 : ℝ) 0)

/-- The actual native trace plane is the full inverse image of the
selected common chart plane under the literal finite fibre derivative. -/
theorem trineGluingChordReadout_derivative_mem_plane
    {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
    (u : Strip D input output) (T : StripProductTransport (trineSpatialIndexedMap u.map))
    (ψ : Chart) (side : Bool) (s : ℝ) (Q : Submodule ℝ Fibre)
    (hFlat : ψ.toOpenPartialHomeomorph.IsImage
      (chordFlow D 0 (time side) ⁻¹' stripLabels globalTrine globalEquators side) Q)
    (hDim : Module.finrank ℝ Q = 3)
    (hSource : (trineSpatialFeatures u.map T (trineSpatialEdge side s), (0 : Fibre)) ∈
      trineGluingChordReadoutDomain u.map D ψ)
    (hInv : (fiberDerivative (trineGluingChordReadout u.map D ψ)
      (trineSpatialFeatures u.map T (trineSpatialEdge side s), 0)).IsInvertible) :
    ∀ x : Fibre,
      fiberDerivative (trineGluingChordReadout u.map D ψ)
        (trineSpatialFeatures u.map T (trineSpatialEdge side s), 0) x ∈ Q ↔
      x ∈ trineSpatialPlanes u.map T (trineSpatialStripEdges u) side s := by
  let q := trineSpatialEdge side s
  let a := trineSpatialFeatures u.map T q
  let F (x : Fibre) := trineGluingChordReadout u.map D ψ (a, x)
  let L := fiberDerivative (trineGluingChordReadout u.map D ψ) (a, 0)
  have hD : HasFDerivAt F L 0 := hasFDerivAt_fiberDerivative (trineGluingChordReadout u.map D ψ)
    (((contDiffOn_trineGluingChordReadout u.map D ψ _ hSource).contDiffAt
      ((isOpen_trineGluingChordReadoutDomain u.map D ψ).mem_nhds hSource)).differentiableAt (by simp))
  have hOpen : IsOpen {x : Fibre | (a, x) ∈ trineGluingChordReadoutDomain u.map D ψ} :=
    (isOpen_trineGluingChordReadoutDomain u.map D ψ).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hBall⟩ := Metric.mem_nhds_iff.mp (hOpen.mem_nhds hSource)
  apply TrineGluing.derivative_mem_plane_iff_of_fibre F L hD
    (trineSpatialPlanes u.map T (trineSpatialStripEdges u) side s) Q hr ?_ hInv
    ((trineSpatialPlanes_finrank u.map T (trineSpatialStripEdges u) side s).trans hDim.symm)
  intro x hx hxr
  have hValid := hBall hxr
  change (a, x) ∈ trineGluingChordReadoutDomain u.map D ψ at hValid
  change ψ (trineGluingChordReadoutPoint u.map D (a, x)) ∈ Q
  apply (hFlat.apply_mem_iff hValid.2).2
  change chordFlow D 0 (time side) (trineGluingChordReadoutPoint u.map D (a, x)) ∈
    stripLabels globalTrine globalEquators side
  have ht : (q.2 : ℝ) = time side := by cases side <;> rfl
  rw [trineGluingChordReadoutPoint_features, ht,
    chordFlow_trans D isSymplectic_trineProductForm.isNondegenerate, chordFlow_self]
  exact trineSpatialCompactTube_boundary u.map T (trineSpatialStripEdges u) side s x hx

end JainFirst.Pairwise.TrineAmbient
