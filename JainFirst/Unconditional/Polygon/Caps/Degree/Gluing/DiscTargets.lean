module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.StripSide

/-!
# The disc target maps of GZ (node `cap-degree`, package B)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c, the excision proof of (11.9), targets: the
target pieces are moved to the glued disc target `L⁴(D; ℂ^rk)` by the cutoff and the cap target
transport `capTargetOf S A = ((2 conj f) w)⁻¹ • A` of the datum `S` (the transport under which the cap
symbol becomes `∂̄`, `cap_conj`), through the generic `exists_discTarget`, `exists_polygonTarget`.

* body: `gzA₁₃Y = (χ capTargetOf Sin A) ∘ bodyWriteY`, `gzB₃₁Y = bodyReadY ∘ (χ capTargetInvOf Sin A)`;
* caps: `gzA₂₃Y (y, y') = σ_in capTargetOf Sin A y + σ_out capTargetOf Sout A y'`,
  `gzB₃₂Y u = (σ_in capTargetInvOf Sin A u, σ_out capTargetInvOf Sout A u)`;
* the source-side assembled maps `gzA₁₃`, `gzB₃₁` (`DiscMaps.lean`), `gzA₂₃`, `gzB₃₂` are recalled.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.NativeInterface.PolygonEndLocalization
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.DiscSobolev
open AffineEndRadiiCaps

local instance : Fact ((1 : ℝ≥0∞) ≤ ((4 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

local notation "i₁" => AffineEndRadiiCaps.firstInput hn
local notation "τ" => gzShift R

section Targets

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ci co : StripTransverseModel V}
  {P : Bool → ℝ → Submodule ℝ V} {L L' δ : ℝ} {rk : ℕ} {A : V ≃L[ℝ] (Fin rk → ℂ)}
  (h : GZHyp R ci co P L L' δ A)
  {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {form : SmoothTwoForm IM M} (K₀in : Perturbation (form := form) (inputCapDomain d))
  (K₀out : Perturbation (form := form) (outputCapDomain d hn))

local notation "Sin" => inputCapSobolevData R i₁ L δ
local notation "Sout" => outputCapSobolevData R L' δ

include h in
theorem gzSin_valid : (Sin).Valid (inputCapDomain d) :=
  inputCapSobolevData_valid R i₁ (by linarith [h.hL]) δ

include h in
theorem gzSout_valid : (Sout).Valid (outputCapDomain d hn) :=
  outputCapSobolevData_valid R (by linarith [h.hL']) δ

/-! #### The body -/

include h in
theorem exists_gzBodyTgt : ∃ Q : PolygonLp (V := V) (Sin) 4 →L[ℝ] gzY₃ rk,
    ∀ y, (Q y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun z ↦ gzChi R z • capTargetOf (Sin) A z (y z) := by
  obtain ⟨K, hK, hKd, hχK⟩ := exists_compact_gzChi R
  obtain ⟨Q, hQ⟩ := exists_discTarget (gzSin_valid R h)
    ((contDiffOn_gzChi R).smul (contDiffOn_capTargetOf A (gzSin_valid R h))).continuousOn hK hKd
    (fun w hw ↦ by simp [hχK w hw])
  exact ⟨Q, fun y ↦ (hQ y).trans (EventuallyEq.of_eq (funext fun z ↦ rfl))⟩

include h in
theorem exists_gzBodyTgtInv : ∃ Q : gzY₃ rk →L[ℝ] PolygonLp (V := V) (Sin) 4,
    ∀ y, (Q y : ℂ → V) =ᵐ[(Sin).measure] fun z ↦ gzChi R z • capTargetInvOf (Sin) A z (y z) := by
  obtain ⟨K, hK, hKd, hχK⟩ := exists_compact_gzChi R
  obtain ⟨Q, hQ⟩ := exists_polygonTarget (gzSin_valid R h)
    ((contDiffOn_gzChi R).smul (contDiffOn_capTargetInvOf A (gzSin_valid R h))).continuousOn hK hKd
    (fun w hw ↦ by simp [hχK w hw])
  exact ⟨Q, fun y ↦ (hQ y).trans (EventuallyEq.of_eq (funext fun z ↦ rfl))⟩

/-- The body target transport to the disc. -/
@[expose] def gzBodyTgt : PolygonLp (V := V) (Sin) 4 →L[ℝ] gzY₃ rk :=
  Classical.choose (exists_gzBodyTgt R h)

/-- The disc target transport to the body carrier. -/
@[expose] def gzBodyTgtInv : gzY₃ rk →L[ℝ] PolygonLp (V := V) (Sin) 4 :=
  Classical.choose (exists_gzBodyTgtInv R h)

theorem gzBodyTgt_ae (y : PolygonLp (V := V) (Sin) 4) :
    (gzBodyTgt R h y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun z ↦
      gzChi R z • capTargetOf (Sin) A z (y z) :=
  Classical.choose_spec (exists_gzBodyTgt R h) y

theorem gzBodyTgtInv_ae (y : gzY₃ rk) :
    (gzBodyTgtInv R h y : ℂ → V) =ᵐ[(Sin).measure] fun z ↦ gzChi R z • capTargetInvOf (Sin) A z (y z) :=
  Classical.choose_spec (exists_gzBodyTgtInv R h) y

/-- **`Q.a₁₃`**: the strip body target to the disc target. -/
@[expose] def gzA₁₃Y : StripLp (E := V) 4 →L[ℝ] gzY₃ rk :=
  (gzBodyTgt R h).comp (bodyWriteY (V := V) R h.hL h.hδ K₀in)

/-- **`Q.b₃₁`**: the disc target to the strip body target. -/
@[expose] def gzB₃₁Y : gzY₃ rk →L[ℝ] StripLp (E := V) 4 :=
  (bodyReadY (V := V) R h.hL h.hδ K₀in).comp (gzBodyTgtInv R h)

/-! #### The caps -/

include h in
theorem exists_gzInTgt : ∃ Q : inputCapY (V := V) R i₁ L δ →L[ℝ] gzY₃ rk,
    ∀ y, (Q y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun z ↦
      gzSigmaIn R z • capTargetOf (Sin) A z (y z) := by
  obtain ⟨Q, hQ⟩ := exists_discTarget (gzSin_valid R h)
    ((((contDiffOn_capCutoffOf (R := R) (ρ := gzRho n) (fun _ ↦ one_pos) (firstInput hn)).mono
      (surface_subset_closedBall' (inputCapDomain d))).smul
      (contDiffOn_capTargetOf A (gzSin_valid R h))).continuousOn)
    (isCompact_capRegionOf (fun _ ↦ one_pos) _) (capRegion_subset_inputCap R)
    (fun w hw ↦ by simp [capCutoffOf_eq_zero_of_not_mem hw])
  exact ⟨Q, fun y ↦ (hQ y).trans (EventuallyEq.of_eq (funext fun z ↦ rfl))⟩

include h in
theorem exists_gzOutTgt : ∃ Q : outputCapY (V := V) R L' δ →L[ℝ] gzY₃ rk,
    ∀ y, (Q y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun z ↦
      gzSigmaOut R z • capTargetOf (Sout) A z (y z) := by
  obtain ⟨Q, hQ⟩ := exists_discTarget (gzSout_valid R h)
    ((((contDiffOn_capCutoffOf (R := R) (ρ := gzRho n) (fun _ ↦ one_pos) 0).mono
      (surface_subset_closedBall' (outputCapDomain d hn))).smul
      (contDiffOn_capTargetOf A (gzSout_valid R h))).continuousOn)
    (isCompact_capRegionOf (fun _ ↦ one_pos) _) (capRegion_subset_outputCap R)
    (fun w hw ↦ by simp [capCutoffOf_eq_zero_of_not_mem hw])
  exact ⟨Q, fun y ↦ (hQ y).trans (EventuallyEq.of_eq (funext fun z ↦ rfl))⟩

include h in
theorem exists_gzInTgtInv : ∃ Q : gzY₃ rk →L[ℝ] inputCapY (V := V) R i₁ L δ,
    ∀ y, (Q y : ℂ → V) =ᵐ[(Sin).measure] fun z ↦
      gzSigmaIn R z • capTargetInvOf (Sin) A z (y z) := by
  obtain ⟨Q, hQ⟩ := exists_polygonTarget (gzSin_valid R h)
    ((((contDiffOn_capCutoffOf (R := R) (ρ := gzRho n) (fun _ ↦ one_pos) (firstInput hn)).mono
      (surface_subset_closedBall' (inputCapDomain d))).smul
      (contDiffOn_capTargetInvOf A (gzSin_valid R h))).continuousOn)
    (isCompact_capRegionOf (fun _ ↦ one_pos) _) (capRegion_subset_inputCap R)
    (fun w hw ↦ by simp [capCutoffOf_eq_zero_of_not_mem hw])
  exact ⟨Q, fun y ↦ (hQ y).trans (EventuallyEq.of_eq (funext fun z ↦ rfl))⟩

include h in
theorem exists_gzOutTgtInv : ∃ Q : gzY₃ rk →L[ℝ] outputCapY (V := V) R L' δ,
    ∀ y, (Q y : ℂ → V) =ᵐ[(Sout).measure] fun z ↦
      gzSigmaOut R z • capTargetInvOf (Sout) A z (y z) := by
  obtain ⟨Q, hQ⟩ := exists_polygonTarget (gzSout_valid R h)
    ((((contDiffOn_capCutoffOf (R := R) (ρ := gzRho n) (fun _ ↦ one_pos) 0).mono
      (surface_subset_closedBall' (outputCapDomain d hn))).smul
      (contDiffOn_capTargetInvOf A (gzSout_valid R h))).continuousOn)
    (isCompact_capRegionOf (fun _ ↦ one_pos) _) (capRegion_subset_outputCap R)
    (fun w hw ↦ by simp [capCutoffOf_eq_zero_of_not_mem hw])
  exact ⟨Q, fun y ↦ (hQ y).trans (EventuallyEq.of_eq (funext fun z ↦ rfl))⟩

/-- The input cap target to the disc. -/
@[expose] def gzInTgt : inputCapY (V := V) R i₁ L δ →L[ℝ] gzY₃ rk :=
  Classical.choose (exists_gzInTgt R h)

/-- The output cap target to the disc. -/
@[expose] def gzOutTgt : outputCapY (V := V) R L' δ →L[ℝ] gzY₃ rk :=
  Classical.choose (exists_gzOutTgt R h)

/-- The disc target to the input cap. -/
@[expose] def gzInTgtInv : gzY₃ rk →L[ℝ] inputCapY (V := V) R i₁ L δ :=
  Classical.choose (exists_gzInTgtInv R h)

/-- The disc target to the output cap. -/
@[expose] def gzOutTgtInv : gzY₃ rk →L[ℝ] outputCapY (V := V) R L' δ :=
  Classical.choose (exists_gzOutTgtInv R h)

theorem gzInTgt_ae (y : inputCapY (V := V) R i₁ L δ) :
    (gzInTgt R h y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun z ↦
      gzSigmaIn R z • capTargetOf (Sin) A z (y z) :=
  Classical.choose_spec (exists_gzInTgt R h) y

theorem gzOutTgt_ae (y : outputCapY (V := V) R L' δ) :
    (gzOutTgt R h y : ℂ → Fin rk → ℂ) =ᵐ[discMeasure] fun z ↦
      gzSigmaOut R z • capTargetOf (Sout) A z (y z) :=
  Classical.choose_spec (exists_gzOutTgt R h) y

theorem gzInTgtInv_ae (y : gzY₃ rk) :
    (gzInTgtInv R h y : ℂ → V) =ᵐ[(Sin).measure] fun z ↦
      gzSigmaIn R z • capTargetInvOf (Sin) A z (y z) :=
  Classical.choose_spec (exists_gzInTgtInv R h) y

theorem gzOutTgtInv_ae (y : gzY₃ rk) :
    (gzOutTgtInv R h y : ℂ → V) =ᵐ[(Sout).measure] fun z ↦
      gzSigmaOut R z • capTargetInvOf (Sout) A z (y z) :=
  Classical.choose_spec (exists_gzOutTgtInv R h) y

/-- **`Q.a₂₃`**: the two cap targets to the disc target. -/
@[expose] def gzA₂₃Y : gzY₂ R V L L' δ →L[ℝ] gzY₃ rk :=
  (gzInTgt R h).coprod (gzOutTgt R h)

/-- **`Q.b₃₂`**: the disc target to the two cap targets. -/
@[expose] def gzB₃₂Y : gzY₃ rk →L[ℝ] gzY₂ R V L L' δ :=
  (gzInTgtInv R h).prod (gzOutTgtInv R h)

end Targets

end JainFirst.Unconditional.Polygon.Caps.Degree
