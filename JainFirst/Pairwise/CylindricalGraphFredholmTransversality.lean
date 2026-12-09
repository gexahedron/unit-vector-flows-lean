module

public import JainFirst.Pairwise.CylindricalGraphFredholmEnds
import all JainFirst.Pairwise.NativeCylindricalDiagonalFibreStrips
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage

/-!
# Transversality of the original cylindrical graph embeddings

Every intersection of a literal test graph with the completed upper trace is
at one of its original selected crossings.  The compact nondegeneracy and the
nonzero planar slope imply complementary tangent spaces at that very point.
The retained-height endpoints use the prescribed original reference family;
its identical Hamiltonian flows identify the moved lower parametrizations
pointwise, not only their supports.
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

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IC" => compactModel edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- At any of the three exact crossings, compact transversality is enough:
the actual upper tangent is the proved horizontal end tangent. -/
theorem selected_crossing_tangent_isCompl
    (P : StripData (sphereProductForm (Dart E))) (s : Finset E) (i : Fin 3)
    (he : i = 1 → edge ∉ s)
    (hCompact : ∀ (p : V → TrineLevel) (q : NativeStageCarrier (endIndex edge s i).1),
      movedLowerParam G φ edge P p =
        compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i) q →
      IsCompl (mfderiv IV IC (movedLowerParam G φ edge P) p).range
        (mfderiv (nativeStageModel (endIndex edge s i).1) IC
          (compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i)) q).range)
    {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (p : ℝ × (V → TrineLevel))
    (q : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
    (hcross : cobordismFixedPlanarParam profile p.1 = nativeCylindricalSelectedEndPoint W i)
    (hslope : deriv profile p.1 ≠ 0)
    (hpq : lowerEmbedding G φ edge P hprofile p = upperEmbedding edge hR s q) :
    IsCompl (mfderiv (𝓘(ℝ).prod IV) IA (lowerEmbedding G φ edge P hprofile) p).range
      (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
        (upperEmbedding edge hR s) q).range := by
  have hmem : lowerEmbedding G φ edge P hprofile p ∈ range (upperEmbedding edge hR s) :=
    ⟨q, hpq.symm⟩
  rw [upperEmbedding_range, lowerEmbedding_apply] at hmem
  have hcompact : movedLowerParam G φ edge P p.2 ∈
      NativeCylindricalDiagonal.Fibre.compactUpper hR (remainingStage edge s)
        (nativeCylindricalSelectedEndPoint W i) := by
    rw [← hcross]
    exact hmem
  rw [selected_fibre_eq_compactEnd_range edge hR W s i he] at hcompact
  obtain ⟨e, heq⟩ := hcompact
  have heq' : movedLowerParam G φ edge P p.2 =
      compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i) e := by
    simpa only [compactEndEmbedding_apply] using heq.symm
  have hx : p.1 = (nativeCylindricalSelectedEndPoint W i).re := congrArg Complex.re hcross
  have hdomain : (p.1,e) ∈ endCylinderDomain edge hR W s i := by
    rw [hx]
    exact selectedEnd_mem_domain edge hR W s i e
  let e' : endCylinderDomain edge hR W s i := ⟨(p.1,e), hdomain⟩
  have hcurve : cobordismFixedPlanarParam
      (fun _ : ℝ ↦ (nativeCylindricalSelectedEndPoint W i).im) p.1 =
      cobordismFixedPlanarParam profile p.1 := by
    apply Complex.ext
    · rfl
    · exact (congrArg Complex.im hcross).symm
  have hpoint : horizontalEndEmbedding edge hR W s i e'.val = upperEmbedding edge hR s q := by
    calc
      _ = lowerEmbedding G φ edge P hprofile p := by
        rw [horizontalEndEmbedding_apply, lowerEmbedding_apply]
        change ((cobordismFixedPlanarParam
          (fun _ : ℝ ↦ (nativeCylindricalSelectedEndPoint W i).im) p.1,
          (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i) e).1),
          (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i) e).2) = _
        rw [hcurve, heq]
      _ = _ := hpq
  have hplanes := horizontalEnd_tangent_eq_upper edge hR W s i he e' q hpoint
  have hCompact' : IsCompl
      (mfderiv IV IC (movedLowerEmbedding G φ edge P) p.2).range
      (mfderiv (nativeStageModel (endIndex edge s i).1) IC
        (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i)) e).range := by
    rw [movedLowerEmbedding_coe, compactEndEmbedding_coe]
    exact hCompact p.2 e heq'
  rw [← hplanes]
  exact graph_horizontal_tangent_isCompl RD
    (movedLowerEmbedding G φ edge P)
    (compactEndEmbedding edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i))
    hprofile p.1 (nativeCylindricalSelectedEndPoint W i).im p.2 e
    (congrArg Complex.im hcross) hslope
    ((movedLowerEmbedding_apply G φ edge P p.2).trans heq.symm) hCompact'

/-- Every outgoing intersection has complementary actual native tangent
images, from the original outgoing compact endpoint condition. -/
theorem outgoing_tangent_isCompl
    (P : StripData (sphereProductForm (Dart E))) (s : Finset E)
    (hCompact : ∀ (p : V → TrineLevel) (q : NativeStageCarrier (endIndex edge s 0).1),
      movedLowerParam G φ edge P p =
        compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s 0) q →
      IsCompl (mfderiv IV IC (movedLowerParam G φ edge P) p).range
        (mfderiv (nativeStageModel (endIndex edge s 0).1) IC
          (compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s 0)) q).range)
    (p : ℝ × (V → TrineLevel))
    (q : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
    (hpq : lowerEmbedding G φ edge P
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) p = upperEmbedding edge hR s q) :
    IsCompl (mfderiv (𝓘(ℝ).prod IV) IA
      (lowerEmbedding G φ edge P (contDiff_cylindricalTestProfile W.H (W.C + 1))) p).range
      (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
        (upperEmbedding edge hR s) q).range := by
  have htrace : (lowerEmbedding G φ edge P
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) p).1 ∈ cylindricalTrace hR := by
    rw [hpq, upperEmbedding_apply]
    exact q.1.property
  rw [lowerEmbedding_apply] at htrace
  have hx := ((W.outgoing_incidence p.1 (movedLowerParam G φ edge P p.2).1).mp htrace).1
  apply selected_crossing_tangent_isCompl G φ edge hR W P s 0
    (by intro h; exact False.elim ((by decide : (0 : Fin 3) ≠ 1) h)) hCompact
    (contDiff_cylindricalTestProfile W.H (W.C + 1)) p q
  · rw [hx]
    rfl
  · change deriv W.outgoingProfile p.1 ≠ 0
    rw [hx]
    exact W.crossing_derivatives_neg.1.ne
  · exact hpq

/-- Every incoming intersection is one of the two literal incoming ends,
and both have complementary actual native tangent images. -/
theorem incoming_tangent_isCompl
    (P : StripData (sphereProductForm (Dart E))) (s : Finset E) (he : edge ∉ s)
    (hCompact : ∀ (i : Fin 2) (p : V → TrineLevel)
      (q : NativeStageCarrier (endIndex edge s i.succ).1),
      movedLowerParam G φ edge P p =
        compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i.succ) q →
      IsCompl (mfderiv IV IC (movedLowerParam G φ edge P) p).range
        (mfderiv (nativeStageModel (endIndex edge s i.succ).1) IC
          (compactEndParam edge hR (Fact.out (p := R < 1 / 8)) (endIndex edge s i.succ)) q).range)
    (p : ℝ × (V → TrineLevel))
    (q : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
    (hpq : lowerEmbedding G φ edge P
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) p = upperEmbedding edge hR s q) :
    IsCompl (mfderiv (𝓘(ℝ).prod IV) IA
      (lowerEmbedding G φ edge P (contDiff_cylindricalTestProfile W.H (-W.C - 2))) p).range
      (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
        (upperEmbedding edge hR s) q).range := by
  have htrace : (lowerEmbedding G φ edge P
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) p).1 ∈ cylindricalTrace hR := by
    rw [hpq, upperEmbedding_apply]
    exact q.1.property
  rw [lowerEmbedding_apply] at htrace
  rcases (W.incoming_incidence p.1 (movedLowerParam G φ edge P p.2).1).mp htrace with htor | hant
  · apply selected_crossing_tangent_isCompl G φ edge hR W P s 1 (fun _ ↦ he) (hCompact 0)
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) p q
    · rw [htor.1]
      rfl
    · change deriv W.incomingProfile p.1 ≠ 0
      rw [htor.1]
      exact W.crossing_derivatives_neg.2.1.ne
    · exact hpq
  · apply selected_crossing_tangent_isCompl G φ edge hR W P s 2 (fun _ ↦ he) (hCompact 1)
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) p q
    · rw [hant.1]
      rfl
    · change deriv W.incomingProfile p.1 ≠ 0
      rw [hant.1]
      exact W.crossing_derivatives_neg.2.2.ne
    · exact hpq

section RetainedHeight

variable
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))

omit [Fintype V] [DecidableEq E] in
/-- The retained reference family has literally the same moved lower map,
not just the same support, since its original full Hamiltonian flows agree. -/
theorem movedLowerParam_reference_eq (a : Dart E → Vec3) (i j : Finset E × Bool) :
    movedLowerParam G φ edge (originalHeightData hRef upper hUpper a i) =
      movedLowerParam G φ edge (originalHeightData hRef upper hUpper a j) := by
  funext p
  unfold movedLowerParam
  simp only [Function.comp_apply]
  exact congrArg (coordinates edge) (nativeTraceEnds_heightFlow_reference_eq
    (originalReference hRef upper hUpper i) (originalReference hRef upper hUpper j)
    a 0 1 (vertexBraneParam G φ p))

/-- Physical end nondegeneracy at every supplied original reference gives
the required compact transversality for the single common moved lower map. -/
theorem retained_compactEnd_tangent_isCompl (a : Dart E → Vec3)
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (i : Finset E × Bool) (p : V → TrineLevel) (q : NativeStageCarrier i.1)
    (hpq : movedLowerParam G φ edge (originalHeightData hRef upper hUpper a (∅,false)) p =
      compactEndParam edge hR (Fact.out (p := R < 1 / 8)) i q) :
    IsCompl (mfderiv IV IC
      (movedLowerParam G φ edge (originalHeightData hRef upper hUpper a (∅,false))) p).range
      (mfderiv (nativeStageModel i.1) IC
        (compactEndParam edge hR (Fact.out (p := R < 1 / 8)) i) q).range := by
  rw [movedLowerParam_reference_eq G φ edge hRef upper hUpper a (∅,false) i] at hpq ⊢
  exact compactEnd_tangent_isCompl G φ edge hR (Fact.out (p := R < 1 / 8))
    (originalHeightData hRef upper hUpper a i) i (hEnd i) p q hpq

variable (a : Dart E → Vec3)

/-- Full outgoing transversality for the already retained original height
and references.  No further geometric transversality hypothesis is supplied. -/
theorem retained_outgoing_tangent_isCompl
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (s : Finset E)
    (p : ℝ × (V → TrineLevel))
    (q : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
    (hpq : lowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅,false))
      (contDiff_cylindricalTestProfile W.H (W.C + 1)) p = upperEmbedding edge hR s q) :
    IsCompl (mfderiv (𝓘(ℝ).prod IV) IA
      (lowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅,false))
        (contDiff_cylindricalTestProfile W.H (W.C + 1))) p).range
      (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
        (upperEmbedding edge hR s) q).range :=
  outgoing_tangent_isCompl G φ edge hR W (originalHeightData hRef upper hUpper a (∅,false)) s
    (fun p q hpq ↦ retained_compactEnd_tangent_isCompl G φ edge hR hRef upper hUpper a hEnd
      (endIndex edge s 0) p q hpq) p q hpq

/-- Full incoming transversality at both original components, for the same
retained original height and references. -/
theorem retained_incoming_tangent_isCompl
    (hEnd : ∀ i : Finset E × Bool,
      NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
        (originalHeightData hRef upper hUpper a i)
        (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
    (s : Finset E) (he : edge ∉ s)
    (p : ℝ × (V → TrineLevel))
    (q : cylindricalTrace hR × NativeStageCarrier (remainingActive edge s))
    (hpq : lowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅,false))
      (contDiff_cylindricalTestProfile W.H (-W.C - 2)) p = upperEmbedding edge hR s q) :
    IsCompl (mfderiv (𝓘(ℝ).prod IV) IA
      (lowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅,false))
        (contDiff_cylindricalTestProfile W.H (-W.C - 2))) p).range
      (mfderiv ((IT).prod (nativeStageModel (remainingActive edge s))) IA
        (upperEmbedding edge hR s) q).range :=
  incoming_tangent_isCompl G φ edge hR W (originalHeightData hRef upper hUpper a (∅,false)) s he
    (fun i p q hpq ↦ retained_compactEnd_tangent_isCompl G φ edge hR hRef upper hUpper a hEnd
      (endIndex edge s i.succ) p q hpq) p q hpq

end RetainedHeight

end JainFirst.Pairwise.CylindricalGraphFredholm
