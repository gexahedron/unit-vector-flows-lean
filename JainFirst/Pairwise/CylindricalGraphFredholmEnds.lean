module

public import JainFirst.Pairwise.CylindricalGraphFredholmTangents
import all JainFirst.Pairwise.MixedStageCobordismRelativeLowerFactors

/-!
# Actual cylindrical end tangent identifications

The exact set-theoretic left and right ends of the completed native trace
give open Lagrangian cylinders over the full original compact end carriers.
Their tangent images are identified with the tangent images of the same
constructed upper brane.  No nonpolar chart or abstract product boundary
replaces the trace.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.CylindricalGraphFredholm

open Floer Floer.V4 GraphTrace NativeInterface.V2 NativeCylindricalGraph
  NativeCylindricalReindex NativeCylindricalOriginalEnds
  GraphCoefficients.NativeVertexSupport CylindricalGraphBraneAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

section ProductTangent

variable (D : Type) [Fintype D]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

local notation "IP" => (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "IC" => (ModelWithCorners.prod IP (sphereProductModel D))
local notation "IA" =>
  (ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℂ) IP) (sphereProductModel D))
local notation "Pair" => UnitSphere × UnitSphere
local notation "Compact" => Pair × (D → UnitSphere)
local notation "Ambient" => CobordismFixedBoundaryAmbient (D → UnitSphere)

/-- Compact transversality and a nonzero graph slope give transverse actual
product embeddings, in the original edge-first ambient grouping. -/
theorem graph_horizontal_tangent_isCompl
    (P : SmoothEmbedding I₀ IC ∞ N₀ Compact)
    (Q : SmoothEmbedding I₁ IC ∞ N₁ Compact)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (x height : ℝ) (p : N₀) (q : N₁)
    (hvalue : profile x = height) (hslope : deriv profile x ≠ 0)
    (hpq : P p = Q q)
    (hCompact : IsCompl (mfderiv I₀ IC P p).range (mfderiv I₁ IC Q q).range) :
    IsCompl
      (mfderiv (𝓘(ℝ).prod I₀) IA (cobordismFixedBoundaryLowerEmbedding hprofile P) (x,p)).range
      (mfderiv (𝓘(ℝ).prod I₁) IA
        (cobordismFixedBoundaryLowerEmbedding (contDiff_const (c := height)) Q) (x,q)).range := by
  let A := (Diffeomorph.prodAssocOfModels 𝓘(ℝ, ℂ) IP (sphereProductModel D)
    ℂ Pair (D → UnitSphere) ∞).symm
  have hmap₀ : (cobordismFixedBoundaryLowerEmbedding hprofile P : ℝ × N₀ → Ambient) =
      A ∘ Prod.map (cobordismFixedPlanarParam profile) P := by
    funext z
    rw [cobordismFixedBoundaryLowerEmbedding_apply, Function.comp_apply, Prod.map_apply']
    exact (Diffeomorph.prodAssocOfModels_symm_apply 𝓘(ℝ, ℂ) IP (sphereProductModel D)
      ℂ Pair (D → UnitSphere) ∞ (cobordismFixedPlanarParam profile z.1, P z.2)).symm
  have hmap₁ : (cobordismFixedBoundaryLowerEmbedding
      (contDiff_const (c := height)) Q : ℝ × N₁ → Ambient) =
      A ∘ Prod.map (cobordismFixedPlanarParam (fun _ : ℝ ↦ height)) Q := by
    funext z
    rw [cobordismFixedBoundaryLowerEmbedding_apply, Function.comp_apply, Prod.map_apply']
    exact (Diffeomorph.prodAssocOfModels_symm_apply 𝓘(ℝ, ℂ) IP (sphereProductModel D)
      ℂ Pair (D → UnitSphere) ∞
        (cobordismFixedPlanarParam (fun _ : ℝ ↦ height) z.1, Q z.2)).symm
  have hcurve : cobordismFixedPlanarParam profile x =
      cobordismFixedPlanarParam (fun _ : ℝ ↦ height) x := by
    apply Complex.ext
    · rfl
    · exact hvalue
  have hbase : Prod.map (cobordismFixedPlanarParam profile) P (x,p) =
      Prod.map (cobordismFixedPlanarParam (fun _ : ℝ ↦ height)) Q (x,q) :=
    Prod.ext hcurve hpq
  have hconstant : (show Submodule ℝ ℂ from
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam (fun _ : ℝ ↦ height)) x).range) =
      ℝ ∙ (1 : ℂ) := by
    rw [mixedStageCobordismRelativePlanarTangent_eq contDiff_const]
    congr 2
    apply Complex.ext <;> simp [mixedStageCobordismRelativePlanarGenerator]
  have hprod := isCompl_prod (planar_tangent_isCompl_horizontal hprofile x hslope) hCompact
  rw [← hconstant] at hprod
  have hprod₀ := mfderiv_prodMap
    ((contDiff_cobordismFixedPlanarParam hprofile).contMDiff.mdifferentiableAt (by simp))
    (P.contMDiff.mdifferentiableAt (by simp)) (p := (x,p))
  have hprod₁ := mfderiv_prodMap
    ((contDiff_cobordismFixedPlanarParam (contDiff_const (c := height))).contMDiff.mdifferentiableAt
      (by simp)) (Q.contMDiff.mdifferentiableAt (by simp)) (p := (x,q))
  rw [hmap₀, hmap₁, A.range_mfderiv_diffeomorph_comp (by simp),
    A.range_mfderiv_diffeomorph_comp (by simp), hbase, hprod₀, hprod₁]
  change IsCompl
    (((mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam profile) x).toLinearMap.prodMap
      (mfderiv I₀ IC P p).toLinearMap).range.map _)
    (((mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) (cobordismFixedPlanarParam (fun _ : ℝ ↦ height)) x).toLinearMap.prodMap
      (mfderiv I₁ IC Q q).toLinearMap).range.map _)
  rw [LinearMap.range_prodMap, LinearMap.range_prodMap]
  exact Submodule.isCompl_map (A.mfderivToContinuousLinearEquiv (by simp)
    (Prod.map (cobordismFixedPlanarParam (fun _ : ℝ ↦ height)) Q (x,q))).toLinearEquiv hprod

end ProductTangent

section ActualEnds

variable {E : Type} [Fintype E] [DecidableEq E] (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "hA" =>
  (SmoothTwoForm.IsSymplectic.isNondegenerate
    (SmoothTwoForm.IsSymplectic.prod cylindricalTraceAmbientForm_isSymplectic
      (sphereProductForm_isSymplectic RD)))

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The literal original end embedding has the full selected compact support. -/
theorem compactEnd_selected_range (s : Finset E) (i : Fin 3) :
    range (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i)) =
      compactSupport edge (originalUpper (R := R) edge s i) := by
  rw [compactEndEmbedding_coe, compactEndParam_range,
    ← originalUpper_eq_endRange edge (Fact.out (p := R < 1 / 8)) s i]

/-- Each selected physical fibre is the range of its original full compact
end embedding.  Only the torus branch needs the proper insertion hypothesis. -/
theorem selected_fibre_eq_compactEnd_range (s : Finset E) (i : Fin 3)
    (he : i = 1 → edge ∉ s) :
    NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
      (nativeCylindricalSelectedEndPoint W i) =
      range (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i)) := by
  rw [compactEnd_selected_range]
  fin_cases i
  · exact outgoing_compactUpper edge W s
  · exact torus_compactUpper edge W s (he rfl)
  · exact antidiagonal_compactUpper edge W s

/-- The open horizontal portion of the literal end cylinder. -/
def endCylinderDomain (s : Finset E) (i : Fin 3) :
    TopologicalSpace.Opens (ℝ × NativeStageCarrier (endIndex edge s i).1) :=
  if i = 0 then ⟨{z | W.C < z.1}, isOpen_Ioi.preimage continuous_fst⟩
  else ⟨{z | z.1 < -W.C}, isOpen_Iio.preimage continuous_fst⟩

omit [Fintype E] [Fact (R < 1 / 8)] in
/-- The actual selected crossing lies in its own open cylindrical end. -/
theorem selectedEnd_mem_domain (s : Finset E) (i : Fin 3)
    (p : NativeStageCarrier (endIndex edge s i).1) :
    ((nativeCylindricalSelectedEndPoint W i).re, p) ∈ endCylinderDomain edge hR W s i := by
  fin_cases i
  · change W.C < W.outgoingCrossing
    linarith [W.outgoingCrossing_mem.1]
  · change W.torusCrossing < -W.C
    linarith [W.torusCrossing_mem.2]
  · change W.antidiagonalCrossing < -W.C
    linarith [W.antidiagonalCrossing_mem.2]

/-- A horizontal end cylinder over the same original full compact end carrier. -/
def horizontalEndEmbedding (s : Finset E) (i : Fin 3) :
    SmoothEmbedding (𝓘(ℝ).prod (nativeStageModel (endIndex edge s i).1)) IA ∞
      (ℝ × NativeStageCarrier (endIndex edge s i).1)
      (CobordismFixedBoundaryAmbient (RD → UnitSphere)) :=
  cobordismFixedBoundaryLowerEmbedding
    (contDiff_const (c := (nativeCylindricalSelectedEndPoint W i).im))
    (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i))

@[simp] theorem horizontalEndEmbedding_apply (s : Finset E) (i : Fin 3)
    (p : ℝ × NativeStageCarrier (endIndex edge s i).1) :
    horizontalEndEmbedding edge hR W s i p =
      ((cobordismFixedPlanarParam (fun _ : ℝ ↦ (nativeCylindricalSelectedEndPoint W i).im) p.1,
        (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i) p.2).1),
        (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i) p.2).2) :=
  cobordismFixedBoundaryLowerEmbedding_apply _ _ p

theorem horizontalEndEmbedding_isLagrangian (s : Finset E) (i : Fin 3) :
    (hA).IsLagrangianEmbedding (𝓘(ℝ).prod (nativeStageModel (endIndex edge s i).1))
      (horizontalEndEmbedding edge hR W s i) := by
  apply mixedStageCobordismRelativeLowerEmbedding_isLagrangian RD contDiff_const
    (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i))
  rw [compactEndEmbedding_coe]
  exact (compactEndParam_isLagrangian edge hR (Fact.out (p := R < 1 / 8))
      (endIndex edge s i)).isLagrangianMap

/-- The whole open horizontal cylinder lies in the existing upper brane.
Both incoming components and the outgoing sphere use their literal full supports. -/
theorem horizontalEndEmbedding_mem_upper (s : Finset E) (i : Fin 3)
    (he : i = 1 → edge ∉ s)
    (p : endCylinderDomain edge hR W s i) :
    horizontalEndEmbedding edge hR W s i p.val ∈ range (upperEmbedding edge hR s) := by
  have hp := Set.mem_range_self
    (f := compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i)) p.val.2
  rw [compactEnd_selected_range, compactEndEmbedding_apply] at hp
  rw [upperEmbedding_range]
  change (horizontalEndEmbedding edge hR W s i p.val).1 ∈ cylindricalTrace hR ∧
    (horizontalEndEmbedding edge hR W s i p.val).2 ∈ remainingStage edge s
  rw [horizontalEndEmbedding_apply, compactEndEmbedding_apply]
  change ((cobordismFixedPlanarParam (fun _ : ℝ ↦ (nativeCylindricalSelectedEndPoint W i).im)
      p.val.1, (compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i) p.val.2).1)
      ∈ cylindricalTrace hR) ∧
    (compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i) p.val.2).2
      ∈ remainingStage edge s
  fin_cases i
  · change compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s 0) p.val.2 ∈
      compactSupport edge (nativeTraceOutgoingStage R s edge) at hp
    rw [compactSupport_outgoing] at hp
    refine ⟨?_, hp.2⟩
    apply (W.right _ (show W.C < p.val.1 from p.property)).mpr
    exact ⟨(W.outgoing_level_iff W.outgoingCrossing).mpr rfl, hp.1⟩
  · change compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s 1) p.val.2 ∈
      compactSupport edge (edgeStage s) at hp
    rw [compactSupport_stage edge s (he rfl)] at hp
    refine ⟨?_, hp.2⟩
    apply (W.left _ (show p.val.1 < -W.C from p.property)).mpr
    exact Or.inl ⟨(W.torus_level_iff W.torusCrossing).mpr rfl, hp.1⟩
  · change compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s 2) p.val.2 ∈
      compactSupport edge (edgeStage (insert edge s)) at hp
    rw [compactSupport_stage_insert] at hp
    refine ⟨?_, hp.2⟩
    apply (W.left _ (show p.val.1 < -W.C from p.property)).mpr
    exact Or.inr ⟨(W.antidiagonal_level_iff W.antidiagonalCrossing).mpr rfl, hp.1⟩

/-- Actual end tangent equality in the original trace atlas and original
remaining-stage atlas.  The upper point itself is retained by injectivity. -/
theorem horizontalEnd_tangent_eq_upper (s : Finset E) (i : Fin 3)
    (he : i = 1 → edge ∉ s)
    (p : endCylinderDomain edge hR W s i)
    (q : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
    (hpq : horizontalEndEmbedding edge hR W s i p.val = upperEmbedding edge hR s q) :
    (mfderiv (𝓘(ℝ).prod (nativeStageModel (endIndex edge s i).1)) IA
      (horizontalEndEmbedding edge hR W s i) p.val).range =
    (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
      (upperEmbedding edge hR s) q).range :=
  tangent_range_eq_of_local_range hA (horizontalEndEmbedding edge hR W s i).contMDiff
    (horizontalEndEmbedding_isLagrangian edge hR W s i).isLagrangianMap
    (upperEmbedding_isLagrangian edge hR s) (endCylinderDomain edge hR W s i)
    (horizontalEndEmbedding_mem_upper edge hR W s i he) p q hpq

end ActualEnds

end JainFirst.Pairwise.CylindricalGraphFredholm
