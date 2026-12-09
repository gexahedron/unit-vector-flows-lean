module

public import JainFirst.NativeInterface.V2.QuadrilateralEndpoint
public import JainFirst.NativeInterface.V2.CommonOutputSewingCoordinates
import all JainFirst.NativeInterface.V2.QuadrilateralEndpoint
import all JainFirst.NativeInterface.V2.CommonOutputSewingCoordinates
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.QuadrilateralReflection

/-! Recover the actual positive chart from convergence to either endpoint. -/

open Filter Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer CommonOutputSewing

set_option backward.isDefEq.respectTransparency false

/-- The two actual endpoint charts, with the common child-output coordinate
at the second input. -/
def quadrilateralEndpointChart (s : Fin 2) :
    OpenPartialHomeomorph (SewingParameters 1 0) (NormalizedDomain 3) :=
  Fin.cases oneNodeSewingChart (fun _ ↦ secondInputSewingChart) s

theorem quadrilateralEndpointChart_source (s : Fin 2) :
    (quadrilateralEndpointChart s).source = {p | SewingPositive p} := by
  fin_cases s
  · rfl
  · exact secondInputSewingChart_source

/-- Input reversal exchanges the endpoints of the normalized cross-ratio. -/
theorem quadrilateralCrossRatio_reflect (d : NormalizedDomain 3) :
    quadrilateralCrossRatio (reflectQuadrilateral d) = 1 - quadrilateralCrossRatio d := by
  let θ := d.val.angle 2
  have hθ : θ ∈ Ioo 0 (2 * Real.pi) := normalized_angle_two_mem d
  have hθ' : 2 * Real.pi - θ ∈ Ioo 0 (2 * Real.pi) :=
    ⟨sub_pos.mpr hθ.2, sub_lt_self _ hθ.1⟩
  have hC : boundaryCayleyCoordinate (2 * Real.pi - θ) = -boundaryCayleyCoordinate θ := by
    apply strictMono_boundaryCayleyAngle.injective
    rw [boundaryCayleyAngle_coordinate hθ', TwoEdgeCorner.boundaryCayleyAngle_neg,
      boundaryCayleyAngle_coordinate hθ]
  change (boundaryCayleyCoordinate (2 * Real.pi - θ) - a) / (b - a) =
    1 - (boundaryCayleyCoordinate θ - a) / (b - a)
  rw [hC]
  field_simp [sub_ne_zero.mpr a_lt_b.ne']
  linarith [TwoEdgeCorner.b_eq_neg_a]

/-- Any normalized quadruple sequence approaching the first endpoint admits
the actual first chart parameters on a tail. -/
theorem firstInputChart_recovers_of_crossRatio (ds : ℕ → NormalizedDomain 3)
    (h : Tendsto (fun k ↦ quadrilateralCrossRatio (ds k)) atTop (𝓝 0)) :
    ∃ seq : ℕ → SewingParameters 1 0,
      (∀ᶠ k in atTop, SewingPositive (seq k) ∧ oneNodeSewingChart (seq k) = ds k) ∧
      Tendsto seq atTop (𝓝 (oneNodeParameter 0)) := by
  have hs : Tendsto (fun k ↦ recoverScale (ds k)) atTop (𝓝 0) := h
  refine ⟨fun k ↦ oneNodeParameter (recoverParameter (ds k)), ?_, ?_⟩
  · filter_upwards [hs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with k hk
    have hT := mem_chartTarget_of_recoverScale_lt hk
    exact ⟨(sewingPositive_iff_parameter _).mpr (recoverParameter_pos hT), recoverParameter_right_inv hT⟩
  · exact continuous_oneNodeParameter.continuousAt.tendsto.comp (recoverParameter_tendsto_zero ds hs)

/-- Approach to the other endpoint is recovered in the actual common-source
second chart. The reflected chart is used only for its parent-coordinate map. -/
theorem secondInputChart_recovers_of_crossRatio (ds : ℕ → NormalizedDomain 3)
    (h : Tendsto (fun k ↦ quadrilateralCrossRatio (ds k)) atTop (𝓝 1)) :
    ∃ seq : ℕ → SewingParameters 1 0,
      (∀ᶠ k in atTop, SewingPositive (seq k) ∧ secondInputSewingChart (seq k) = ds k) ∧
      Tendsto seq atTop (𝓝 (oneNodeParameter 0)) := by
  have href' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_self] at href'
  have href : Tendsto (fun k ↦ quadrilateralCrossRatio (reflectQuadrilateral (ds k))) atTop (𝓝 0) :=
    href'.congr fun k ↦ (quadrilateralCrossRatio_reflect (ds k)).symm
  obtain ⟨seq, hseq, hzero⟩ := firstInputChart_recovers_of_crossRatio (fun k ↦ reflectQuadrilateral (ds k)) href
  refine ⟨fun k ↦ reparamInverse (seq k), ?_, reparamInverse_tendsto_zero seq hzero⟩
  have hs : Tendsto (fun k ↦ scaleAt (seq k)) atTop (𝓝 0) := scaleAt_tendsto_zero seq hzero
  have hQ : 0 < maxNormalizedScale := by
    unfold maxNormalizedScale
    positivity [sewingWeight_pos]
  filter_upwards [hseq, hs.eventually (Iio_mem_nhds hQ)] with k hk hsmall
  have ht : seq k ∈ reparamTarget := ⟨hk.1, hsmall⟩
  refine ⟨reparamInverse_mem _ ht, ?_⟩
  change reflectQuadrilateral (oneNodeSewingChart (reparam (reparamInverse (seq k)))) = ds k
  rw [reparam_right_inv _ ht, hk.2, reflectQuadrilateral_reflect]

/-- The actual endpoint chart is recovered on a tail of every normalized
quadrilateral sequence with a triangular component limit. -/
theorem quadrilateralEndpointChart_recovers {O : Type} (X : Fin 4 → O) (Y : Fin 3 → O)
    (ds : ℕ → NormalizedDomain 3) (d : Domain 2) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (h : V4.ComponentLimit X Y (fun k ↦ (ds k).val) d φ π) :
    ∃ s : Fin 2, ∃ seq : ℕ → SewingParameters 1 0,
      (∀ᶠ k in atTop, SewingPositive (seq k) ∧ quadrilateralEndpointChart s (seq k) = ds k) ∧
      Tendsto seq atTop (𝓝 (oneNodeParameter 0)) ∧
      Tendsto (fun k ↦ quadrilateralCrossRatio (ds k)) atTop (𝓝 (if s = 0 then 0 else 1)) := by
  rcases quadrilateralCrossRatio_tendsto_endpoint X Y ds d φ π h with hleft | hright
  · obtain ⟨seq, hseq, hlim⟩ := firstInputChart_recovers_of_crossRatio ds hleft
    exact ⟨0, seq, hseq, hlim, hleft⟩
  · obtain ⟨seq, hseq, hlim⟩ := secondInputChart_recovers_of_crossRatio ds hright
    exact ⟨1, seq, hseq, hlim, hright⟩

end JainFirst.NativeInterface.V2
