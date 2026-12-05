module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes.Reduction
public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Compact.Companion
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame

/-!
# Assembly of `SameFibreSplit D` from S1, S2 and S3

Agent `ds3`, 5 Dec 2026. The same-fibre split (`Interfaces.lean`, package S) is the conjunction of

* S1 (`ds1`, built): the compact companion `Dc` on the compact centre in `K`, centred with zero value and derivative
  (`Compact.exists_compactCompanion`);
* S2 (`ds1`): the symbol identity — in the certified product frame `F = id ⊕ K`, the centre symbol of `C` is the planar
  `∂ₛ + i∂ₜ` direct sum the centre symbol of `Dc` (`SameFibreSymbolIdentity`, exactly the shape of `ds1`'s acceptance
  statement `centreSymbol_sameFibre_ae`, specialised to the literal lower graph brane);
* S3 (this folder): the trace planes of `F` are the planar slope lines times those of `K`, and the block reduction
  (`sameFibre_planes_blockReduction`).

`sameFibreSplit_of_symbolIdentity : SameFibreSymbolIdentity D → SameFibreSplit D` is the checked assembly; S2 is the
only hypothesis.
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

local instance assemblyFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance assemblyVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance assemblySphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable (D : Type) [Fintype D]

local instance assemblyRestManifold : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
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
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rm" => ((ℂ × (R² × R²)) × (D → R²))
local notation "RV" => ((R² × R²) × (D → R²))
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

/-- **Package S2 as the assembly consumes it** (the shape of `ds1`'s `centreSymbol_sameFibre_ae`, specialised to the
literal lower graph brane): for zero-H data `A`, `Q` that are the product `i ⊕ J_Q` near the fibre over `c`, a strip `u`
that is the fibre insertion at `c` of a compact strip `v`, a product frame `F = id ⊕ K` (frame and matrix), any weighted
section `C` of `A` at `u` and any weighted section `Dc` of `Q` on a compact tube of the compact centre in `K`: the centre
symbol of `C` is the planar `∂ₛ + i∂ₜ` direct sum the centre symbol of `Dc`, almost everywhere. -/
def SameFibreSymbolIdentity : Prop :=
  ∀ (A : StripData σM) (_hA : ∀ t x, A.hamiltonian (t, x) = 0)
    (Q : StripData σK) (_hQ : ∀ t x, Q.hamiltonian (t, x) = 0)
    {c : ℂ} {Z : Set ℂ} (_hZ : IsOpen Z) (_hcZ : c ∈ Z) (_hSplit : ProductNearFibre D A Q Z)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt)
    (j₁ : SmoothEmbedding I₁ IM ∞ N₁ Tgt) (k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt)
    {L₀ L₁ : Set Tgt} {input output : HamiltonianChord A L₀ L₁} (u : Strip A input output)
    {x y : HamiltonianChord Q (range k₀) (range k₁)} (v : Strip Q x y)
    (_huv : u.map = NativeCylindricalDiagonal.Fibre.insertMap c v.map)
    (F : CobordismFixedBoundaryAmbientFrame iM u.map)
    (K : CobordismFixedBoundaryAmbientFrame iK (projC u.map))
    (_hFK : ∀ q x, F.frame q x = ((x.1.1, (K.frame q (x.1.2, x.2)).1), (K.frame q (x.1.2, x.2)).2))
    (_hMK : ∀ q x, F.matrix q x = ((x.1.1, (K.matrix q (x.1.2, x.2)).1), (K.matrix q (x.1.2, x.2)).2))
    (T : CobordismFixedBoundaryCompactTube iM (cobordismFixedBoundaryLowerEmbedding hσ k₀) j₁ u.map F.matrix)
    {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ Rm} (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (Tc : CobordismFixedBoundaryCompactTube iK k₀ k₁ (projC u.map) K.matrix)
    {δc : ℝ} {planesc : Bool → ℝ → Submodule ℝ RV} (Dc : CobordismFixedBoundarySpatialSectionData Q Tc δc planesc),
    ∀ᵐ z ∂μ, ∀ q : Rm × Rm × Rm,
      C.centreSymbol z q =
        ((q.2.1.1.1 + scalarStripComplexStructure q.2.2.1.1,
          (Dc.centreSymbol z ((q.1.1.2, q.1.2), (q.2.1.1.2, q.2.1.2), (q.2.2.1.2, q.2.2.2))).1),
         (Dc.centreSymbol z ((q.1.1.2, q.1.2), (q.2.1.1.2, q.2.1.2), (q.2.2.1.2, q.2.2.2))).2)

/-- **The assembly of package S.** S1 (`Compact.exists_compactCompanion`, proved), S3
(`sameFibre_planes_blockReduction`, proved) and the symbol identity S2 give the same-fibre split. -/
theorem sameFibreSplit_of_symbolIdentity
    (hS2 : SameFibreSymbolIdentity D (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (N₀ := N₀) (N₁ := N₁) (N₂ := N₂)) :
    SameFibreSplit D (I₀ := I₀) (I₁ := I₁) (I₂ := I₂) (N₀ := N₀) (N₁ := N₁) (N₂ := N₂) := by
  intro A hA Q hQ σ hσ y₀ m hm hneg Z hZ hcZ hSplit k₀ j₁ k₁ hL₁ hK₁ hUpper L₀ L₁ hRange₀ hRange₁
    input output u x y v huv F K hFK hMK T δ hδ hδm C _hC0 _hCz _hCd
  have hv : v.map = projC u.map := by
    ext q : 1
    rw [huv]
    rfl
  obtain ⟨h₀, h₁, Tc, Dc, hD0, hDz, hDd⟩ :=
    Compact.exists_compactCompanion D u Q hQ k₀ k₁ v hv F K hMK T C δ hδ
  have hsym := hS2 A hA Q hQ hZ hcZ hSplit hσ k₀ j₁ k₁ u v huv F K hFK hMK T C Tc Dc
  obtain ⟨hF, hS⟩ := sameFibre_planes_blockReduction D A Q hσ y₀ m hm hneg k₀ j₁ k₁ hL₁ hK₁ hUpper
    hRange₀ hRange₁ u v huv F K hFK T δ hδ hδm C h₀ h₁ Tc Dc hsym
  exact ⟨h₀, h₁, Tc, Dc, hD0, hDz, hDd, hF, hS⟩

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Planes
