module

public import JainFirst.Pairwise.TrineSpatialMaslovRoundFrame
public import JainFirst.Pairwise.TrineSpatialNormalizedComplexFrame
public import JainFirst.DeterminantSquareFrame

/-!
# Common actual Hamiltonian chord faces for the trine round frames

Pointwise agreement of the physical normalized frames on a common chord
face gives identical round principal structures, all intermediate gauges,
and the actual extending determinant frames there. The common normalized
face data are supplied by the actual inverse-flow derivatives.
-/

@[expose] public noncomputable section

open Bundle Complex Function Manifold Set TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Native.Slice.Block Native.StripAnalysis TrineReindex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "P" => Fin 3 → UnitSphere
local notation "V" => Fin 3 → EuclideanSpace ℝ (Fin 2)
local notation "F" => Fin 3 → ℂ
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Q" => ChordInterval × ChordInterval
local notation "H" => EuclideanSpace ℂ (Fin 3)
local notation "edge" d:max => (ite (d = true) chordFinish chordStart : ChordInterval)

variable (f g : C(Q, TrineProduct))
  (A : ∀ q : Q, TangentSpace I₃ (f q) ≃L[ℝ] H)
  (B : ∀ q : Q, TangentSpace I₃ (g q) ≃L[ℝ] H)

private theorem trineMaslovIndexedFrame_eq (q r : Q) (hp : f q = g r)
    (hAB : ∀ v : Fibre, A q v = B r v) :
    trineMaslovIndexedFrame f A q = trineMaslovIndexedFrame g B r := by
  have hi (x : H) : ((A q).symm x : Fibre) = (B r).symm x := by
    apply (A q).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, hAB, ContinuousLinearEquiv.apply_symm_apply]
  apply DFunLike.ext
  intro x
  let L (p : TrineProduct) (v : Fibre) : V := trineMaslovToIndexed p v
  change L (f q) ((A q).symm x) = L (g r) ((B r).symm x)
  exact (congrArg (fun p ↦ L p ((A q).symm x)) hp).trans (congrArg (L (g r)) (hi x))

/-- At a common physical point with the same actual readout, the transported
round structure agrees exactly. -/
theorem trineMaslovRoundPrincipal_eq (q r : Q) (hp : f q = g r)
    (hAB : ∀ v : Fibre, A q v = B r v) :
    trineMaslovRoundPrincipal f A q = trineMaslovRoundPrincipal g B r := by
  have he := trineMaslovIndexedFrame_eq f g A B q r hp hAB
  apply AlmostComplexStructure.ext
  intro v
  rw [trineMaslovRoundPrincipal_apply, trineMaslovRoundPrincipal_apply]
  let J (p : P) (w : V) : V := potentialProductStructure (Fin 3) p w
  change (trineMaslovIndexedFrame f A q).symm
    (J (toPi (f q)) (trineMaslovIndexedFrame f A q v)) =
    (trineMaslovIndexedFrame g B r).symm
      (J (toPi (g r)) (trineMaslovIndexedFrame g B r v))
  rw [he, hp]
  rfl

variable (T : StripProductTransport (trineSpatialIndexedMap f))
  (S : StripProductTransport (trineSpatialIndexedMap g))
  (hAc : Continuous fun q ↦ (A q).toContinuousLinearMap.comp (trineSpatialCenterFrame f T q).toContinuousLinearMap)
  (hBc : Continuous fun q ↦ (B q).toContinuousLinearMap.comp (trineSpatialCenterFrame g S q).toContinuousLinearMap)
  (form : SymplecticForm H) (hform : ∀ v w, (inner ℂ v w).im = form v w)
  (hAω : ∀ q v w, form (A q v) (A q w) = trineProductForm.eval₂ (f q) v w)
  (hBω : ∀ q v w, form (B q v) (B q w) = trineProductForm.eval₂ (g q) v w)

local notation "GA" => trineMaslovRoundGauge f T A hAc form hform hAω
local notation "GB" => trineMaslovRoundGauge g S B hBc form hform hBω
local notation "Φ" => trineMaslovRoundComplexFrame f T A hAc form hform hAω
local notation "Ψ" => trineMaslovRoundComplexFrame g S B hBc form hform hBω

/-- All intermediate gauges agree on paired points of the common chord faces. -/
theorem trineMaslovRoundGauge_eq (z : I) (q r : Q) (hp : f q = g r)
    (hAB : ∀ v : Fibre, A q v = B r v) :
    GA (z, q) = GB (z, r) :=
  trineMaslovCompatibleGauge_eq_of_structure_eq form hform
    (trineMaslovRoundPrincipalMap f T A hAc) (trineMaslovRoundPrincipal_compatible f A form hAω)
    (trineMaslovRoundPrincipalMap g S B hBc) (trineMaslovRoundPrincipal_compatible g B form hBω)
    z q r (trineMaslovRoundPrincipal_eq f g A B q r hp hAB)

/-- The two genuine extending complex frames coincide at such paired points. -/
theorem trineMaslovRoundComplexFrame_eq (q r : Q) (hp : f q = g r)
    (hAB : ∀ v : Fibre, A q v = B r v) : Φ q = Ψ r := by
  have hg := trineMaslovRoundGauge_eq f g A B T S hAc hBc form hform hAω hBω 1 q r hp hAB
  have he := trineMaslovIndexedFrame_eq f g A B q r hp hAB
  apply DFunLike.ext
  intro x
  rw [trineMaslovRoundComplexFrame_apply, trineMaslovRoundComplexFrame_apply]
  let L (p : P) (v : V) : F := sphereProductComplexCoordinateFrame (Fin 3) p v
  change L (toPi (f q)) (trineMaslovIndexedFrame f A q ((GA (1, q)).symm (trineMaslovComplexModel.symm x))) =
    L (toPi (g r)) (trineMaslovIndexedFrame g B r ((GB (1, r)).symm (trineMaslovComplexModel.symm x)))
  rw [hp, he, hg]
  rfl

/-- The actual squared determinant frames coincide on paired common chord
points, including their base points in the literal block tangent core. -/
theorem trineMaslovRoundDeterminantFrame_eq (q r : Q) (hp : f q = g r)
    (hAB : ∀ v : Fibre, A q v = B r v) :
    squaredDeterminantFrame blockComplexTangentCore (trineSpatialIndexedMap f) Φ
      (continuous_trineMaslovRoundComplexFrame_totalSpace f T A hAc form hform hAω) q =
    squaredDeterminantFrame blockComplexTangentCore (trineSpatialIndexedMap g) Ψ
      (continuous_trineMaslovRoundComplexFrame_totalSpace g S B hBc form hform hBω) r := by
  apply TotalSpace.ext
  · exact congrArg toPi hp
  · apply heq_of_eq
    change LinearMap.det ((Φ q).toLinearEquiv : F →ₗ[ℂ] F) ^ 2 =
      LinearMap.det ((Ψ r).toLinearEquiv : F →ₗ[ℂ] F) ^ 2
    rw [trineMaslovRoundComplexFrame_eq f g A B T S hAc hBc form hform hAω hBω q r hp hAB]

/-- There are actual continuous symplectic normalized frames with literally
the same readout on the whole of each prescribed common frozen chord. -/
theorem exists_trineSpatial_commonNormalizedTangentReadouts
    (f g : C(Q, TrineProduct))
    (T : StripProductTransport (trineSpatialIndexedMap f))
    (S : StripProductTransport (trineSpatialIndexedMap g))
    (D : StripData trineProductForm)
    (ε : ℝ) (other : Bool) (input : Bool → Bool)
    (hH : ∀ t x, D.hamiltonian (t, x) = globalHamiltonian ε x)
    (hf : ∀ (d : Bool) t, f (edge d, t) = globalArcEndPoint other (input d))
    (hg : ∀ (d : Bool) t, g (edge d, t) = globalArcEndPoint other (input d))
    (U : Set TrineProduct) (hU : globalTrine ∩ globalEquators ⊆ U)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, ∀ v : TangentSpace I₃ p,
      D.complexStructure.tangentEndomorphism (t, p) v = globalStructure p v) :
    ∃ (A : ∀ q : Q, TangentSpace I₃ (f q) ≃L[ℝ] H)
      (B : ∀ q : Q, TangentSpace I₃ (g q) ≃L[ℝ] H),
      Continuous (fun q ↦ (A q).toContinuousLinearMap.comp (trineSpatialCenterFrame f T q).toContinuousLinearMap) ∧
      Continuous (fun q ↦ (B q).toContinuousLinearMap.comp (trineSpatialCenterFrame g S q).toContinuousLinearMap) ∧
      (∀ q v, A q (D.complexStructure.tangentEndomorphism ((q.2 : ℝ), f q) v) = Complex.I • A q v) ∧
      (∀ q v, B q (D.complexStructure.tangentEndomorphism ((q.2 : ℝ), g q) v) = Complex.I • B q v) ∧
      (∀ q v w, (inner ℂ (A q v) (A q w)).im = trineProductForm.eval₂ (f q) v w) ∧
      (∀ q v w, (inner ℂ (B q v) (B q w)).im = trineProductForm.eval₂ (g q) v w) ∧
      ∀ (d : Bool) t (v : Fibre), A (edge d, t) v = B (edge d, t) v := by
  obtain ⟨A, hAc, hAI, hAω, hAe⟩ :=
    exists_trineSpatial_normalizedTangentReadout f T D ε other input hH hf U hU hJ
  obtain ⟨B, hBc, hBI, hBω, hBe⟩ :=
    exists_trineSpatial_normalizedTangentReadout g S D ε other input hH hg U hU hJ
  refine ⟨A, B, hAc, hBc, hAI, hBI, hAω, hBω, fun d t v ↦ (hAe d t v).trans ?_⟩
  exact (hBe d t v).symm

end JainFirst.Pairwise.TrineAmbient
