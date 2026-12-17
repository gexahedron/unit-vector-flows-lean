module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.Conjugation
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.TracePlanes
public import JainFirst.Pairwise.CobordismFixedBoundaryCentreSymbol

/-!
# Package S3: the block reduction of the same-fibre section (closing theorem)

Agent `ds3`, 5 Dec 2026. Brief: `research/agents/cyl_end_data/BRIEF_DIAGONAL_PROOF.md`; plan:
`research/agents/cyl_end_data/diagonal/survey/PLAN.md` §3 steps 5–6.

`sameFibre_planes_blockReduction`: with the data of `SameFibreSplit D` (`Interfaces.lean`) — the literal lower graph
brane of slope `m < 0` at the crossing, a Lagrangian upper brane over the crossing, `u` the fibre insertion of `v`, the
certified product frame `F = id ⊕ K` and a weighted section `C` of `A` at `u` on the trace planes of `F` at
`0 ≤ δ < -arctan m` — and any weighted section `Dc` of `Q` on the trace planes of `K` whose centre symbol is the compact
block of that of `C` (the identity `(∂ₛ + i∂ₜ) ⊕ Dc` of package S2, in exactly the shape of `ds1`'s
`centreSymbol_sameFibre_ae`):

* `C` Fredholm ⇒ `Dc` Fredholm, and
* `Dc` onto ⇒ `C` onto.

Proof: both linearizations are the jet operators of their centre symbols (`linearization_eq_centreSymbol`); the trace
planes of `F` are the planar slope lines times those of `K` (`productFrame_tracePlanes_mem_iff`); the reassociation
conjugates the operator of `C` into the binary operator (`stripJetOperator_fibreTransport`), whose planar block is
invertible below the gap (`reassoc_blockReduction`).

`sameFibre_compactCentre_mem_range` supplies the two compact boundary witnesses `h₀`, `h₁` from the same data.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.Pairwise.NativeCylindricalAdmissible

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local instance reductionFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance reductionVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance reductionSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable (D : Type) [Fintype D]

local instance reductionRestManifold : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "μ" => (volume.restrict openStrip : Measure (ℝ × ℝ))
local notation "Tgt" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Cpt" => ((UnitSphere × UnitSphere) × (D → UnitSphere))
local notation "IM" => NativeCylindricalAdmissible.Model D
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))
local notation "iM" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "iK" => cobordismFixedBoundary_compactProductInclusion D
local notation "σM" => NativeCylindricalAdmissible.form D
local notation "σK" => NativeCylindricalEdgeFirst.compactForm D
local notation "hσK" => (SmoothTwoForm.IsNondegenerate.prod
    (SmoothTwoForm.IsNondegenerate.prod isSymplectic_sphereAreaForm.isNondegenerate
      isSymplectic_sphereAreaForm.isNondegenerate)
    (SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic D)))
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rm" => ((ℂ × (R² × R²)) × (D → R²))
local notation "projC" => cobordismFixedBoundary_compactCentre D

variable {B₀ H₀ N₀ B₁ H₁ N₁ B₂ H₂ N₂ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ B₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂]

/-- The compact centre of a fibre-inserted strip on the two literal branes lies on the two compact branes (the
boundary witnesses `h₀`, `h₁` of `SameFibreSplit`). -/
theorem sameFibre_compactCentre_mem_range
    {A : StripData σM} {Q : StripData σK} {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (y₀ : ℝ)
    (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt)
    (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Tgt) (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt)
    (hUpper : UpperOverCrossing D j₁ k₁ (cobordismFixedPlanarParam σ y₀))
    {L₀ L₁ : Set Tgt} (hRange₀ : range (cobordismFixedBoundaryLowerEmbedding hσ k₀) = L₀)
    (hRange₁ : range j₁ = L₁) {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    {x y : HamiltonianChord Q (range k₀) (range k₁)} (v : Strip Q x y)
    (huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam σ y₀) v.map) :
    (∀ s, projC u.map (s, chordStart) ∈ range k₀) ∧ (∀ s, projC u.map (s, chordFinish) ∈ range k₁) := by
  have huc : ∀ q, (u.map q).1.1 = cobordismFixedPlanarParam σ y₀ := by
    intro q
    rw [huv]
    rfl
  exact ⟨compactCentre_start_mem_range D hσ k₀ u.map
      (fun s ↦ mixedStageCobordismRelative_mem_range_of_eq _ hRange₀ (u.atLower s)),
    compactCentre_finish_mem_range D j₁ k₁ hUpper u.map huc
      (fun s ↦ mixedStageCobordismRelative_mem_range_of_eq _ hRange₁ (u.atUpper s))⟩

/-- **Package S3 (closing theorem): planes and block reduction of the same-fibre section.** With the data of
`SameFibreSplit D` and any compact section `Dc` on the trace planes of `K` whose centre symbol is the compact block of
the centre symbol of `C` (`hsym`, the S2 identity `(∂ₛ + i∂ₜ) ⊕ Dc`): `C` Fredholm ⇒ `Dc` Fredholm, and, below the planar
gap, `Dc` onto ⇒ `C` onto. -/
theorem sameFibre_planes_blockReduction
    (A : StripData σM) (Q : StripData σK)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (y₀ m : ℝ) (hm : HasDerivAt σ m y₀) (hneg : m < 0)
    (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt)
    (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Tgt) (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt)
    (hL₁ : (form_isSymplectic D).isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hK₁ : (hσK).IsLagrangianEmbedding I₂ k₁)
    (hUpper : UpperOverCrossing D j₁ k₁ (cobordismFixedPlanarParam σ y₀))
    {L₀ L₁ : Set Tgt} (hRange₀ : range (cobordismFixedBoundaryLowerEmbedding hσ k₀) = L₀)
    (hRange₁ : range j₁ = L₁) {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    {x y : HamiltonianChord Q (range k₀) (range k₁)} (v : Strip Q x y)
    (huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap (cobordismFixedPlanarParam σ y₀) v.map)
    (F : CobordismFixedBoundaryAmbientFrame iM u.map)
    (K : CobordismFixedBoundaryAmbientFrame iK (projC u.map))
    (hFK : ∀ q x, F.frame q x = ((x.1.1, (K.frame q (x.1.2, x.2)).1), (K.frame q (x.1.2, x.2)).2))
    (T : CobordismFixedBoundaryCompactTube iM (cobordismFixedBoundaryLowerEmbedding hσ k₀) j₁ u.map F.matrix)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδm : δ < -Real.arctan m)
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes (cobordismFixedBoundaryLowerEmbedding hσ k₀) j₁ u.map F.frame
        (fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (⇑(cobordismFixedBoundaryLowerEmbedding hσ k₀))
          hRange₀ (u.atLower s))
        (fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (⇑j₁) hRange₁ (u.atUpper s))))
    (h₀ : ∀ s, projC u.map (s, chordStart) ∈ range k₀)
    (h₁ : ∀ s, projC u.map (s, chordFinish) ∈ range k₁)
    (Tc : CobordismFixedBoundaryCompactTube iK k₀ k₁ (projC u.map) K.matrix)
    (Dc : CobordismFixedBoundarySpatialSectionData Q Tc δ
      (cobordismFixedBoundaryTracePlanes k₀ k₁ (projC u.map) K.frame h₀ h₁))
    (hsym : ∀ᵐ z ∂μ, ∀ q : Rm × Rm × Rm,
      C.centreSymbol z q =
        ((q.2.1.1.1 + scalarStripComplexStructure q.2.2.1.1,
          (Dc.centreSymbol z ((q.1.1.2, q.1.2), (q.2.1.1.2, q.2.1.2), (q.2.2.1.2, q.2.2.2))).1),
         (Dc.centreSymbol z ((q.1.1.2, q.1.2), (q.2.1.1.2, q.2.1.2), (q.2.2.1.2, q.2.2.2))).2)) :
    (C.linearization.IsFredholm → Dc.linearization.IsFredholm) ∧
      (Surjective Dc.linearization → Surjective C.linearization) := by
  have huc : ∀ q, (u.map q).1.1 = cobordismFixedPlanarParam σ y₀ := by
    intro q
    rw [huv]
    rfl
  have hP := productFrame_tracePlanes_mem_iff D hσ y₀ m hm k₀ j₁ k₁ hL₁ hK₁ hUpper u.map huc F K hFK
    (fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (⇑(cobordismFixedBoundaryLowerEmbedding hσ k₀))
      hRange₀ (u.atLower s))
    (fun s ↦ mixedStageCobordismRelative_mem_range_of_eq (⇑j₁) hRange₁ (u.atUpper s)) h₀ h₁
  have hb := reassoc_blockReduction hneg hδ hδm _ _ hP C.centreSymbol Dc.centreSymbol hsym
  rw [C.linearization_eq_centreSymbol, Dc.linearization_eq_centreSymbol]
  exact hb

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes
