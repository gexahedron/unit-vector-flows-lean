module

public import JainFirst.NativeInterface.V2.GraphPolygonAmbientCoefficientGuard
public import JainFirst.NativeInterface.V2.HarmonicBlockAmbientTarget
public import JainFirst.Floer.V4.PolygonCharts.SphereProductAmbientHamiltonianOperator

/-! The Banach Hamiltonian parameter acts through the exact graph tube's
vertical frame and the actual moved source directions. -/

public noncomputable section

open Function Manifold Matrix Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2250000

variable {V E O Y : Type} [Fintype E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {n : ℕ} (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n + 1) → Option V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "D" => Dart E
local notation "Pₛ" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → Vec3)
local notation "Iᵣ" => 𝓘(ℝ, Raw)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n + 1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "S" => ((Fin (n - 2) → ℝ) × ℂ)
local notation "Args" => (S × (Z × Fibre))
local notation "σ" => sphereProductForm D

variable (pair : O → O → StripData (sphereProductForm (Dart E)))
  (X : Fin (n + 1) → O)
  (J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hJ : (sphereProductForm (Dart E)).Compatible J)
  (x₀ : Dart E → UnitSphere)
  (H₀ H₁ : ((Fin (n - 2) → ℝ) × ℂ) × (Dart E → Vec3) → Y →L[ℝ] ℝ)

/-- Pair the source coordinates with the actual ambient tube value. -/
def graphPolygonHamiltonianTargetValue (q : Args) : S × Raw :=
  (q.1, graphPolygonTransportAmbient G φ labels x₀ q.2)

private theorem contDiff_graphPolygonHamiltonianTargetValue :
    ContDiff ℝ ∞ (graphPolygonHamiltonianTargetValue G φ labels x₀) :=
  contDiff_fst.prodMk ((contDiff_graphPolygonTransportAmbient G φ labels x₀).comp contDiff_snd)

/-- Parameter coefficient for the cylindrical residual. The precise signs
are from the Hamiltonian correction in its longitudinal and partner slots. -/
def graphPolygonHamiltonianParameterCoefficient (q : Args) : Y →L[ℝ] (ℝ →L[ℝ] Fibre) :=
  let y := graphPolygonHamiltonianTargetValue G φ labels x₀ q
  let K₀ := sphereProductAmbientHamiltonianOperator D H₀ y
  let K₁ := sphereProductAmbientHamiltonianOperator D H₁ y
  let J' := harmonicBlockAmbientStructure D hn d₀ pair X J hJ y
  let R := graphPolygonAmbientRead G φ labels x₀ q.2
  let c := ContinuousLinearMap.smulRightL ℝ ℝ Fibre (ContinuousLinearMap.id ℝ ℝ)
  c.comp (R.comp (J'.comp K₀ - K₁))

/-- All coefficient smoothness is in the finite spatial features; the
Hamiltonian parameter remains in its original operator norm. -/
theorem contDiffOn_graphPolygonHamiltonianParameterCoefficient {U : Set (S × Raw)}
    (hU : IsOpen U) (h₀ : ContDiffOn ℝ ∞ H₀ U) (h₁ : ContDiffOn ℝ ∞ H₁ U)
    (hRaw : MapsTo Prod.snd U (sphereProductAmbientOpen D : Set Raw)) {W : Set Args}
    (hTarget : MapsTo (graphPolygonHamiltonianTargetValue G φ labels x₀) W U)
    (hSrc : MapsTo Prod.fst W (harmonicBlockCoefficientGuard hn d₀ δ))
    (hTube : MapsTo Prod.snd W (graphPolygonAmbientCoefficientGuard G φ labels x₀)) :
    ContDiffOn ℝ ∞ (graphPolygonHamiltonianParameterCoefficient G φ labels hn d₀ pair X J hJ x₀ H₀ H₁) W := by
  have hT := (contDiff_graphPolygonHamiltonianTargetValue G φ labels x₀).contDiffOn (s := W)
  have hJ' := (harmonicBlockAmbientStructure_contDiffOn D hn d₀ δ pair X J hJ).comp hT
    (fun q hq ↦ ⟨hSrc hq, hRaw (hTarget hq)⟩)
  have hA := (contDiffOn_sphereProductAmbientHamiltonianOperator D hU h₀ hRaw).comp hT hTarget
  have hB := (contDiffOn_sphereProductAmbientHamiltonianOperator D hU h₁ hRaw).comp hT hTarget
  have hR := (contDiffOn_graphPolygonAmbientRead G φ labels x₀).comp contDiffOn_snd hTube
  exact contDiffOn_const.clm_comp (hR.clm_comp ((hJ'.clm_comp hA).sub hB))

variable {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d₀.val u)

/-- The actual ambient frame sends both Hamiltonian fields to the original
intrinsic tangent fibre. This is the cofactor used by the affine section. -/
theorem graphPolygonHamiltonianParameterCoefficient_eq
    {w : ℂ} (v : Fibre) (q : S) (r : Y) (t : ℝ)
    (hTube : (A.features w, v) ∈ graphPolygonAmbientCoefficientGuard G φ labels (u 0))
    (e : Fibre ≃L[ℝ] TangentSpace Iₛ (A.tube G φ labels (w,v)))
    (he : e.toContinuousLinearMap = mfderiv 𝓘(ℝ, Fibre) Iₛ (fun v' ↦ A.tube G φ labels (w,v')) v)
    (h₀ : DifferentiableAt ℝ H₀ (q, sphereProductInclusion D (A.tube G φ labels (w,v))))
    (h₁ : DifferentiableAt ℝ H₁ (q, sphereProductInclusion D (A.tube G φ labels (w,v))))
    {K₀ K₁ : Pₛ → ℝ}
    (hK₀ : ∀ y, H₀ (q, sphereProductInclusion D y) r = K₀ y)
    (hK₁ : ∀ y, H₁ (q, sphereProductInclusion D y) r = K₁ y) :
    let y := A.tube G φ labels (w,v)
    graphPolygonHamiltonianParameterCoefficient G φ labels hn d₀ pair X J hJ (u 0) H₀ H₁
      (q,(A.features w,v)) r t = t • e.symm
        ((harmonicBlockTransportedStructure hn d₀ pair J hJ X q).toEndomorphism y
          ((σ).hamiltonianVectorField K₀ y) - (σ).hamiltonianVectorField K₁ y) := by
  let a := (A.features w, v)
  let y := A.tube G φ labels (w,v)
  let B : Fibre →L[ℝ] Raw := mfderiv Iₛ Iᵣ (sphereProductInclusion D) y
  have hT : graphPolygonTransportAmbient G φ labels (u 0) a = sphereProductInclusion D y :=
    congrFun (A.transportAmbient_eq_tube G φ labels w) v
  have hVert : fiberDerivative (graphPolygonTransportAmbient G φ labels (u 0)) a = B.comp e.toContinuousLinearMap := by
    rw [he]
    exact graphPolygonAmbientVertical_eq_native G φ labels (u 0) (A.parameters w) v
  let R := graphPolygonAmbientRead G φ labels (u 0) a
  have hVertAt (k : Fibre) : fiberDerivative (graphPolygonTransportAmbient G φ labels (u 0)) a k = B (e k) :=
    DFunLike.congr_fun hVert k
  have hR (k : TangentSpace Iₛ y) : R (B k) = e.symm k := by
    calc
      R (B k) = R (fiberDerivative (graphPolygonTransportAmbient G φ labels (u 0)) a (e.symm k)) := by
        rw [hVertAt (e.symm k)]
        exact congrArg (fun j : Fibre ↦ R (B j)) (e.apply_symm_apply k).symm
      _ = e.symm k := graphPolygonAmbientRead_apply G φ labels (u 0) hTube (e.symm k)
  have hV₀ := sphereProductAmbientHamiltonianOperator_eq D H₀ q y r h₀ hK₀
  have hV₁ := sphereProductAmbientHamiltonianOperator_eq D H₁ q y r h₁ hK₁
  let Z₀ := (σ).hamiltonianVectorField K₀ y
  let Z₁ := (σ).hamiltonianVectorField K₁ y
  let J₀ := (harmonicBlockTransportedStructure hn d₀ pair J hJ X q).toEndomorphism y
  change t • R (harmonicBlockAmbientStructure D hn d₀ pair X J hJ
      (q, graphPolygonTransportAmbient G φ labels (u 0) a)
        (sphereProductAmbientHamiltonianOperator D H₀ (q, graphPolygonTransportAmbient G φ labels (u 0) a) r) -
      sphereProductAmbientHamiltonianOperator D H₁ (q, graphPolygonTransportAmbient G φ labels (u 0) a) r) =
    t • e.symm (J₀ Z₀ - Z₁)
  rw [hT, hV₀, hV₁]
  change t • R (harmonicBlockAmbientStructure D hn d₀ pair X J hJ
      (q, sphereProductInclusion D y) (B Z₀) - B Z₁) = _
  have hAJ : harmonicBlockAmbientStructure D hn d₀ pair X J hJ
      (q, sphereProductInclusion D y) (B Z₀) = B (J₀ Z₀) :=
    harmonicBlockAmbientStructure_apply_inclusion D hn d₀ pair X J hJ q y Z₀
  rw [hAJ, ← B.map_sub, hR]

end JainFirst.NativeInterface.V2
