module

public import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Interfaces
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.Bridge
public import JainFirst.Pairwise.CobordismFixedBoundarySameFibreSymbol
public import JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm
public import TauCeti.Analysis.Fredholm.Prod
import all JainFirst.Pairwise.CobordismFixedBoundaryFullAmbientNorm
import all JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryRetainedProductFrame

/-!
# Short packages of `cylindrical-test-curves--diagonal-split-transfer` (survey `dst`)

* `norm_mfderiv_compactProductInclusion`: the compact factor `(S² × S²) × (D → S²) ↪ (ℝ³ × ℝ³) × (D → ℝ³)` of the
  maintained ambient inclusion has isometric differential for the model norms (the compact analogue of
  `norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion`).
* `compact_surjective_of_actualStripStateRegular` (package B, chart independence on the compact factor): realized-chart
  regularity of a zero-H compact strip gives surjectivity of every Fredholm weighted section in any frame of its compact
  centre (the generic `Conjugacy.surjective_linearization_of_actualStripStateRegular` on `M = Compact`).
* `exists_crossing_planarCap` (package W, the planar gap): one positive cap below the planar gaps
  `-arctan σ'(y)` of the three literal crossings of the test window; below it the three planar scalar operators are
  invertible (`isInvertible_incomingPlanarSlope_of_weight_lt`).
* `isFredholm_compact_of_binary` (package F, the Fredholm half of the block reduction): for a block-diagonal symbol
  `(∂ₛ + i∂ₜ) ⊕ D` on the product planes `(slope line, horizontal line) × Q`, Fredholm of the binary operator gives
  Fredholm of the compact block (`stripBinaryJetOperator_components`, `IsFredholm.of_prodMap_right`). The surjectivity
  half is the proved `sameFibreSymbol_surjective_of_compact`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false

local instance diagonalPackagesFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "μ" => (volume.restrict openStrip : Measure (ℝ × ℝ))

/-! ## Package F: Fredholm of the compact block -/

section Binary

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Package F.** For a block-diagonal symbol whose planar block is the principal `∂ₛ + i∂ₜ` (any planes `Pp` on
`ℂ`) and whose compact block is `D`, on the product planes `Pp × Q`: if the binary weighted operator is Fredholm, so is
the compact block. -/
theorem isFredholm_compact_of_binary {δ : ℝ} (Pp : Bool → ℝ → Submodule ℝ ℂ)
    (Q : Bool → ℝ → Submodule ℝ V)
    (A : Lp (((ℂ × V) × (ℂ × V) × (ℂ × V)) →L[ℝ] (ℂ × V)) ∞ μ)
    (D : Lp ((V × V × V) →L[ℝ] V) ∞ μ)
    (hs : ∀ᵐ z ∂μ, ∀ q : (ℂ × V) × (ℂ × V) × (ℂ × V),
      A z q = (q.2.1.1 + scalarStripComplexStructure q.2.2.1, D z (q.1.2, q.2.1.2, q.2.2.2)))
    (hA : (stripJetOperator δ (stripBinaryPlanes Pp Q) 4 A).IsFredholm) :
    (stripJetOperator δ Q 4 D).IsFredholm := by
  have hs' : ∀ᵐ z ∂μ, ∀ q : (ℂ × V) × (ℂ × V) × (ℂ × V),
      A z q = (scalarStripPrincipalSymbol z (q.1.1, q.2.1.1, q.2.2.1), D z (q.1.2, q.2.1.2, q.2.2.2)) := by
    filter_upwards [hs, scalarStripPrincipalSymbol_ae] with z hA hB
    intro q
    rw [hA, hB]
  have hc := stripBinaryJetOperator_components δ Pp Q 4 A scalarStripPrincipalSymbol D hs'
  have h1 := hA.equiv_comp (stripBinaryLpEquiv (E := ℂ) (F := V) (p := 4) μ)
  change ((stripBinaryLpEquiv (E := ℂ) (F := V) (p := 4) μ).toContinuousLinearMap.comp
    (stripJetOperator δ (stripBinaryPlanes Pp Q) 4 A)).IsFredholm at h1
  rw [hc] at h1
  have h2 := h1.comp_equiv (stripBinarySourceEquiv δ Pp Q 4).symm
  have he : ((ContinuousLinearMap.prodMap (stripJetOperator δ Pp 4 scalarStripPrincipalSymbol)
        (stripJetOperator δ Q 4 D)).comp
          (stripBinarySourceEquiv δ Pp Q 4).toContinuousLinearMap).comp
        ((stripBinarySourceEquiv δ Pp Q 4).symm : _ →L[ℝ] _) =
      ContinuousLinearMap.prodMap (stripJetOperator δ Pp 4 scalarStripPrincipalSymbol)
        (stripJetOperator δ Q 4 D) := by
    ext x <;> simp
  rw [he] at h2
  exact h2.of_prodMap_right

end Binary

/-! ## Package W: the planar gap of the three crossings -/

section PlanarCap

/-- **Package W.** One positive cap below the planar gaps `-arctan σ'(y)` of the outgoing, torus and antidiagonal
crossings of the test window (all slopes are negative, `crossing_derivatives_neg`); below it the three planar slope
operators are invertible on the weighted completions. -/
theorem exists_crossing_planarCap {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) :
    ∃ ε > (0 : ℝ),
      ε ≤ -Real.arctan (deriv W.outgoingProfile W.outgoingCrossing) ∧
      ε ≤ -Real.arctan (deriv W.incomingProfile W.torusCrossing) ∧
      ε ≤ -Real.arctan (deriv W.incomingProfile W.antidiagonalCrossing) ∧
      ∀ δ : ℝ, 0 ≤ δ → δ < ε →
        (stripConstantPrincipal scalarStripComplexStructure δ
          (incomingPlanarSlopePlanes (deriv W.outgoingProfile W.outgoingCrossing)) 4).IsInvertible ∧
        (stripConstantPrincipal scalarStripComplexStructure δ
          (incomingPlanarSlopePlanes (deriv W.incomingProfile W.torusCrossing)) 4).IsInvertible ∧
        (stripConstantPrincipal scalarStripComplexStructure δ
          (incomingPlanarSlopePlanes (deriv W.incomingProfile W.antidiagonalCrossing)) 4).IsInvertible := by
  obtain ⟨h₀, h₁, h₂⟩ := W.crossing_derivatives_neg
  have p₀ : 0 < -Real.arctan (deriv W.outgoingProfile W.outgoingCrossing) :=
    neg_pos.mpr (Real.arctan_lt_zero.mpr h₀)
  have p₁ : 0 < -Real.arctan (deriv W.incomingProfile W.torusCrossing) :=
    neg_pos.mpr (Real.arctan_lt_zero.mpr h₁)
  have p₂ : 0 < -Real.arctan (deriv W.incomingProfile W.antidiagonalCrossing) :=
    neg_pos.mpr (Real.arctan_lt_zero.mpr h₂)
  refine ⟨min (min (-Real.arctan (deriv W.outgoingProfile W.outgoingCrossing))
      (-Real.arctan (deriv W.incomingProfile W.torusCrossing)))
      (-Real.arctan (deriv W.incomingProfile W.antidiagonalCrossing)),
    lt_min (lt_min p₀ p₁) p₂, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _, ?_⟩
  intro δ hδ hδε
  exact ⟨isInvertible_incomingPlanarSlope_of_weight_lt h₀ hδ
      (hδε.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
    isInvertible_incomingPlanarSlope_of_weight_lt h₁ hδ
      (hδε.trans_le ((min_le_left _ _).trans (min_le_right _ _))),
    isInvertible_incomingPlanarSlope_of_weight_lt h₂ hδ (hδε.trans_le (min_le_right _ _))⟩

end PlanarCap

/-! ## Package B: chart independence on the compact factor -/

section Compact

local instance diagonalPackagesVec3Fact : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance diagonalPackagesSphereManifold : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top

variable (D : Type) [Fintype D]

local instance diagonalPackagesRestManifold : IsManifold (sphereProductModel D) ∞ (D → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

local notation "Cpt" => ((UnitSphere × UnitSphere) × (D → UnitSphere))
local notation "IK" => (ModelWithCorners.prod (ModelWithCorners.prod (𝓡 2) (𝓡 2)) (sphereProductModel D))
local notation "iK" => cobordismFixedBoundary_compactProductInclusion D
local notation "σK" => NativeCylindricalEdgeFirst.compactForm D

/-- The compact factor of the maintained ambient inclusion measures the intrinsic tangent model norm. -/
theorem norm_mfderiv_compactProductInclusion (x : Cpt) (v : TangentSpace IK x) :
    ‖mvfderiv IK (cobordismFixedBoundary_compactProductInclusion D) x v‖ =
      ‖tangentSpaceCastModel IK x v‖ := by
  have hs : ∀ (y : UnitSphere) (w : TangentSpace (𝓡 2) y),
      ‖mvfderiv (𝓡 2) cobordismFixedBoundary_sphereInclusion y w‖ =
        ‖tangentSpaceCastModel (𝓡 2) y w‖ := by
    intro y w
    rw [cobordismFixedBoundary_sphereInclusion_coe]
    exact norm_mvfderiv_unitSphere_coe y w
  have hPair := cobordismFixedBoundary_norm_prodAmbient cobordismFixedBoundary_sphereInclusion
    cobordismFixedBoundary_sphereInclusion hs hs
  have hRight : ∀ (p : D → UnitSphere) (w : TangentSpace (sphereProductModel D) p),
      ‖mvfderiv (sphereProductModel D) (cobordismFixedBoundary_sphereProductInclusion D) p w‖ =
        ‖tangentSpaceCastModel (sphereProductModel D) p w‖ := by
    intro p w
    have he : ⇑(cobordismFixedBoundary_sphereProductInclusion D) = sphereProductInclusion D := by
      rw [cobordismFixedBoundary_sphereProductInclusion, SmoothEmbedding.coe_ofIsSmoothEmbedding]
    rw [he]
    exact norm_mvfderiv_sphereProductInclusion D p w
  exact cobordismFixedBoundary_norm_prodAmbient _ _ hPair hRight x v

variable {B₀ H₀ N₀ B₂ H₂ N₂ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [FiniteDimensional ℝ B₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ B₂ H₂} [I₂.Boundaryless]
  [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂]

/-- **Package B (chart independence on the compact factor).** A zero-H compact strip `v` that is regular in some
realized chart with the two compact embedding branes: every Fredholm weighted spatial section of the compact datum on
any certified frame `K` of a map `mc = v.map`, with its compact tube and the trace planes of `K`, has surjective
linearization. -/
theorem compact_surjective_of_actualStripStateRegular
    {Q : StripData σK} (hQ : ∀ t x, Q.hamiltonian (t, x) = 0)
    {k₀ : SmoothEmbedding I₀ IK ∞ N₀ Cpt} {k₁ : SmoothEmbedding I₂ IK ∞ N₂ Cpt}
    {x y : HamiltonianChord Q (range k₀) (range k₁)} (v : Strip Q x y)
    (mc : C(ChordInterval × ChordInterval, Cpt)) (hv : v.map = mc)
    (K : CobordismFixedBoundaryAmbientFrame iK mc)
    (h₀ : ∀ s, mc (s, chordStart) ∈ range k₀) (h₁ : ∀ s, mc (s, chordFinish) ∈ range k₁)
    (Tc : CobordismFixedBoundaryCompactTube iK k₀ k₁ mc K.matrix) {δ : ℝ}
    (Dc : CobordismFixedBoundarySpatialSectionData Q Tc δ
      (cobordismFixedBoundaryTracePlanes k₀ k₁ mc K.frame h₀ h₁))
    (hFred : Dc.linearization.IsFredholm)
    (hreg : ActualStripStateRegular (cobordismFixedBoundary_embeddingBrane k₀)
      (cobordismFixedBoundary_embeddingBrane k₁) δ v) :
    Surjective Dc.linearization := by
  subst hv
  exact CylindricalRegularity.Conjugacy.surjective_linearization_of_actualStripStateRegular
    (norm_mfderiv_compactProductInclusion D) hQ v h₀ h₁ Dc hFred hreg

end Compact

end JainFirst.Unconditional.CylindricalRegularity.Diagonal
