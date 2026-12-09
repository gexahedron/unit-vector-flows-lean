module

public import JainFirst.Floer.V5.Native.SphereProductPolygonUniversal
public import JainFirst.Floer.V5.Native.PolygonSeedParameterShift
public import JainFirst.NativeInterface.V2.GraphPolygonCenteredNativeFrame
public import JainFirst.NativeInterface.PolygonValueTubeWeightedFrame
public import JainFirst.NativeInterface.PolygonInteriorLinearization
import all JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters

/-! The selected arity-isolated Hamiltonians give surjectivity for the
actual weighted central polygon operator and original section values. -/

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Distributions ENNReal Manifold TauCeti.ComplexManifold TauCeti.ManifoldWeakWhitney

public noncomputable section

namespace JainFirst.Floer.V5.Native

open V4 NativeInterface NativeInterface.V2 MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 2900000

variable {V E O B₁ : Type} [Fintype E] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)
  {L : O → Set (Dart E → UnitSphere)} (pair : O → O → StripData (sphereProductForm (Dart E)))
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (degree : ∀ a b, HamiltonianChord (pair a b) (L a) (L b) → ZMod 2) (X : Fin (n+1) → O)
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
  {F : Fin (n+1) → ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (T : PolygonValueTube (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere)
    d₀.val (harmonicPolygonSobolevData d₀.val hn δ) F p)
  (κ : ℕ → ℂ → (Dart E → UnitSphere) → HamiltonianSeedParameters →L[ℝ] (ℂ →L[ℝ] ℝ))
  (hκ : ∀ r, ContMDiff (𝓘(ℝ,ℂ).prod (sphereProductModel (Dart E)))
    𝓘(ℝ,HamiltonianSeedParameters →L[ℝ] (ℂ →L[ℝ] ℝ)) ∞
      (fun q : ℂ × (Dart E → UnitSphere) ↦ κ r q.1 q.2))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "I₁" => (ModelWithCorners.prod 𝓘(ℝ,ℂ) Iₛ)
local notation "M" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "R" => PolygonLp (V := Fibre) (S) p
local notation "Λ" => HamiltonianSeedParameters
local notation "Covector" => (ℂ →L[ℝ] ℝ)
local notation "Field" => C^∞⟮I₁, OnePoint ℂ × M; 𝓘(ℝ,Covector), Covector⟯
local notation "Geom" => blockFloerGeometry (L := L) pair J hJ degree

local notation "η" => fun r a z x ↦ κ r z x a
local notation "hη" => blockSeedParameterCoefficients_smooth_of_CLM κ hκ
local notation "GeomSeed" a:max => blockSeedParameterGeometry (η) (hη) (Geom) a
local notation "Q" a:max => FloerGeometry.polygonData (GeomSeed a) n X (Subtype.val d₀)

/-- Onto the literal native weighted target at any chosen parameter. The
interior test and section values are the ones of the same native operator. -/
theorem surjective_graphPolygonSelectedUniversal
    (hTube : T.tube = A.tube G φ labels)
    (hu : ContMDiffOn 𝓘(ℝ,ℂ) Iₛ ∞ u d₀.val.surface)
    (param : Λ) (base : (R)) (Op : B₁ →L[ℝ] (R)) (C : Λ →L[ℝ] (R)) (hFredholm : Op.IsFredholm)
    (Jc Bc : ℂ → Fibre →L[ℝ] Fibre)
    (hJc : ContDiffOn ℝ ∞ Jc openDisc) (hBc : ContDiffOn ℝ ∞ Bc openDisc)
    (hSq : ∀ z ∈ openDisc, Jc z * Jc z = -1)
    (htest : ∀ ψ : 𝓓(polygonInteriorOpens,Fibre), ∃ x : B₁, Op x =ᵐ[(S).measure] fun z ↦
      polygonInteriorPrincipalFactor (S) Jc z
        (fderiv ℝ (ψ : ℂ → Fibre) z 1 + Jc z (fderiv ℝ (ψ : ℂ → Fibre) z Complex.I) +
          polygonInteriorZeroth (S) Jc Bc z (ψ z)))
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (f : ℕ → Field) (w : ℕ → ℝ) (hw : ∀ j, 0 < w j)
    (hDense : ∀ g : Field, hamiltonianSeedToC1 g ∈ closure (range (hamiltonianSeedToC1 ∘ f)))
    (hTag : ∀ r s j ζ x, κ r ζ x (lp.single (1 : ℝ≥0∞) (Nat.pair s j) 1) =
      if s = r then w (Nat.pair s j) • f j ((ζ : OnePoint ℂ),x) else 0)
    (hSection : ∀ a, ⇑(base + C a) =ᵐ[(S).measure] fun z ↦ T.weightedFrame 0 u z
      ((Q (param+a)).residualAlong u z ((S).first z))) :
    Surjective (Op.coprod C) := by
  have hS := harmonicPolygonSobolevData_valid d₀.val hn δ
  let K := blockBodyCompactSupport d₀.val
  have hK : K ⊆ d₀.val.surface :=
    (blockBodyCompactSupport_subset_openDisc d₀.val).trans (DiscBoundaryExpansion.openDisc_subset_surface d₀.val)
  obtain ⟨R',J',hR',hJ',hRead⟩ := exists_graphPolygon_center_nativeWeightedFrame G φ labels hn d₀ δ
    A pair J hJ degree X T hTube hu
  have hStruct (a : Λ) : (Q a).complexStructure = ((Geom).polygonData n X d₀.val).complexStructure :=
    blockSeedFamilyFloerGeometry_structure (fun r z x ↦ κ r z x a)
      (blockSeedFamilyParameter_smooth (η) (hη) a) (Geom) X d₀.val
  have hJRead (z : ℂ) (hz : z ∈ K) (k : TangentSpace Iₛ (u z)) :
      J' z (mfderiv Iₛ 𝓘(ℝ,D → Vec3) (sphereProductInclusion D) (u z) k) =
        mfderiv Iₛ 𝓘(ℝ,D → Vec3) (sphereProductInclusion D) (u z) ((Q param).complexStructure z (u z) k) := by
    rw [hStruct param]
    exact (hRead z (hK hz)).2 k
  have hRRead (z : ℂ) (hz : z ∈ K) (k : TangentSpace Iₛ (u z)) :
      R' z (mfderiv Iₛ 𝓘(ℝ,D → Vec3) (sphereProductInclusion D) (u z) k) = T.weightedFrame 0 u z k := by
    rw [T.weightedFrame_apply hS 0 u (hK hz)]
    exact DFunLike.congr_fun (hRead z (hK hz)).1 k
  refine surjective_sphereProductPolygonUniversal_of_selectedAffineSection D hn hS Op C hFredholm
    (hJc.of_le (by simp)) ((contDiffOn_polygonInteriorZeroth hS hJc hBc hSq).of_le (by simp)) hSq
    ((contDiffOn_polygonInteriorPrincipalFactor hS hJc).of_le (by simp))
    (fun z hz ↦ polygonInteriorPrincipalFactor_isInvertible hS
      (DiscBoundaryExpansion.openDisc_subset_surface d₀.val hz) (hSq z hz))
    hp hpt hq hqt htest (Q param) (fun a ↦ Q (param+a)) ?_ u (hu.continuousOn.mono hK)
    (T.weightedFrame 0 u) J' R' (hJ'.continuousOn.mono hK) (hR'.continuousOn.mono hK)
    hJRead hRRead f w hw hDense base hSection ?_ ?_
  · simp only [add_zero]
  · intro a z _
    exact congrFun ((hStruct (param+a)).trans (hStruct param).symm) z
  · intro j z _ x v
    exact blockSeedParameterGeometry_form_shift_eq_add_selectedSingleton κ (hη)
      (fun i ↦ f i) w hTag (Geom) hn X d₀.val j z x v param

end JainFirst.Floer.V5.Native
