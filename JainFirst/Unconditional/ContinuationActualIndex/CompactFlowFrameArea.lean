module

public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeIndex
public import JainFirst.Unconditional.ContinuationActualIndex.CompactOneEndFlowFrame
public import JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSymplecticFrame

/-! Preservation of the model symplectic form by the based full-chord gauge. -/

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

variable (u : C(ChordInterval × ChordInterval, D → UnitSphere)) (T : StripProductTransport u)

theorem form_transport (q : Square) :
    ((hωD).isNondegenerate.symplecticFormAt (u q)).transport
      (T.tangentFromModel q).symm.toLinearEquiv = modelSymplecticForm u := by
  apply SymplecticForm.toBilinForm_injective
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  change (((hωD).isNondegenerate.symplecticFormAt (u q)).transport
    (T.tangentFromModel q).symm.toLinearEquiv) v w = modelSymplecticForm u v w
  rw [SymplecticForm.transport_apply,SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  exact tangentFromModel_eval₂ u T q v w

variable {P : StripData (sphereProductForm D)} {L₀ L₁ : Set (D → UnitSphere)}
    (γ : HamiltonianChord P L₀ L₁) (a : ChordInterval)
    {δ : ℝ} {Q₀ Q₁ : Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
    {Jp Zp : ℝ → (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → EuclideanSpace ℝ (Fin 2))}
    (B : NormalizedEndAttachment δ Q₀ Q₁ Jp Zp)
    (e : (D → EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] TangentSpace (sphereProductModel D) (γ.val chordStart))

theorem flow_preserves
    (hf : ∀ t, u (a,t) = γ.val t)
    (hG : ∀ t ∈ Width, ∀ v : Fibre,
      (T.tangentFromModel (a,chordParameter t) (B.gauge t v) : Fibre) =
        chordFlowTangentTransport P (hωD).isNondegenerate (γ.val chordStart) t (e v))
    (t : ℝ) (ht : t ∈ Width) (v w : Fibre) :
    modelSymplecticForm u (based B t v) (based B t w) = modelSymplecticForm u v w := by
  let x := γ.val chordStart
  let Ω (y : Target) (p q : Fibre) : ℝ := (ωD).eval₂ y p q
  have H (r : ℝ) (hr : r ∈ Width) (p q : Fibre) :
      modelSymplecticForm u (B.gauge r p) (B.gauge r q) = Ω x (e p) (e q) := by
    have hc : u (a,chordParameter r) = chordFlow P 0 r x := by
      have he : (chordParameter r : ℝ) = r := congrArg Subtype.val (projIcc_of_mem zero_le_one hr)
      rw [hf]
      simpa only [x,he] using (chord_eq_flow P (hωD).isNondegenerate γ (chordParameter r)).symm
    rw [← tangentFromModel_eval₂ u T (a,chordParameter r)]
    change Ω (u (a,chordParameter r)) (T.tangentFromModel (a,chordParameter r) (B.gauge r p))
      (T.tangentFromModel (a,chordParameter r) (B.gauge r q)) = _
    rw [hG r hr p,hG r hr q,hc]
    exact chordFlowTangentTransport_area P (hωD) x r (e p) (e q)
  have hc := (H t ht ((B.gauge 0).symm v) ((B.gauge 0).symm w)).trans
    (H 0 (left_mem_Icc.mpr zero_le_one) ((B.gauge 0).symm v) ((B.gauge 0).symm w)).symm
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply] at hc
  exact hc

end JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge
