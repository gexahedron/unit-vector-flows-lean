module

public import JainFirst.Pairwise.MixedStageRelativeCompatibleCoreEuclidean
public import JainFirst.Pairwise.MixedStageRelativeClosedClassIndex

/-!
# The proper-stage relative integer at an arbitrary compatible core

The two analytic round reference operators use the actual curved traces
of the corresponding strips, which need only be round near the prescribed
chords. The two measured models are paired at the same actual chord chart,
so the established closed-class theorem applies with their genuine end
planes and the original signed native determinant sections.
-/

public noncomputable section

open Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Floer.V4.StripProductTransport NativeInterface.V2 Analysis Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 185000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm Dt
local notation "hω" => SmoothTwoForm.IsSymplectic.isNondegenerate (sphereProductForm_isSymplectic Dt)
local notation "C" A:max stage:max => mixedStageChord G A stage
local notation "A₀" a:max => mixedStageRoundData a
local notation "End" b:max => (mixedStageRelativeEdge b, stripTransportMidpoint)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" a:max u:max => MixedStageCompatibleCoreMap.straightened (MixedStageCompatibleCoreMap.ofStrip G u) a
local notation "TPlane" a:max u:max T:max => mixedStageCompatibleCoreSpatialPlanes G φ a (MixedStageCompatibleCoreMap.ofStrip G u) T
local notation "D'" a:max w:max T:max δ:max =>
  (stripConstantPrincipal (modelStructure (u := (U a w))) δ (TPlane a w T) 4)

local instance mixedStageRelativeCompatibleCoreIndexExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The measured comparison computes the actual signed integer for the
round reference operators on the original compatible-core traces. One
positive interval is chosen before the compatible interior is given. -/
theorem exists_mixedStageRelativeCompatibleCoreIndex_eq_native [Nonempty Dt] (axes : Dt → Vec3)
    (hnd : ∀ stage : Finset E, NondegeneratePair (I₀ := Iᵥ) (I₁ := nativeStageModel stage)
      (A₀ axes) hω (vertexBraneParam G φ) (nativeStageParam stage) (chordFlow (A₀ axes) 0))
    (hfinite : ∀ stage : Finset E, Finite (C (A₀ axes) stage)) :
    ∃ ε > (0 : ℝ), ∀ (A : StripData σ),
      A.hamiltonian = (A₀ axes).hamiltonian →
      (∀ stage, MixedStageCompatibleCoreRoundEnds G A stage) →
      ∀ (stage : Finset E) (i o : C A stage) (u v : Strip A i o)
        (T : StripProductTransport (U axes u)) (S : StripProductTransport (U axes v)),
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (U axes u) d) (T.coords d).matrix) →
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate (U axes v) d) (S.coords d).matrix) →
        ∀ δ : ℝ, 0 ≤ δ → δ < ε → (D' axes u T δ).IsFredholm → (D' axes v S δ).IsFredholm →
          (D' axes u T δ).index - (D' axes v S δ).index =
            mixedStageClosedDeterminantMaslov G φ (mixedStageClosedStripDifference G u v) := by
  obtain ⟨ε,hε,hData⟩ := exists_mixedStageRelativeCompatibleCoreEuclidean G φ axes hnd hfinite
  refine ⟨ε,hε, fun A hH hRound ↦ ?_⟩
  obtain ⟨κ,hκ,hData⟩ := hData A hH hRound
  intro stage i o u v T S hT hS δ hδ hδε hF₀ hF₁
  obtain ⟨c,ψ,hModel⟩ := hData stage i o
  obtain ⟨n,e,hu,hn,he,heΩ,hΩ₀,hComp₀,hLag₀,hQLag₀,hProj₀,_,_,hC₀⟩ := hModel u T hT
  obtain ⟨k,f,hv,hk,hf,hfΩ,hΩ₁,hComp₁,hLag₁,hQLag₁,hProj₁,hTrans,hInv,hC₁⟩ := hModel v S hS
  have hkn : k = n := by omega
  subst k
  let Je := stripEuclideanPrincipal (n + 1)
  have he' (x : Fibre) : e (modelStructure (u := U axes u) x) = Je (e x) :=
    (he x).trans (AlmostComplexStructure.ofComplexModule_apply _).symm
  have hf' (x : Fibre) : f (modelStructure (u := U axes v) x) = Je (f x) :=
    (hf x).trans (AlmostComplexStructure.ofComplexModule_apply _).symm
  have hs₀ := stripConstantPrincipal_properties_of_constantFibreEquiv e (modelStructure (u := U axes u)) Je
    he' δ (TPlane axes u T) 4
  have hs₁ := stripConstantPrincipal_properties_of_constantFibreEquiv f (modelStructure (u := U axes v)) Je
    hf' δ (TPlane axes v S) 4
  let P₀ := fun b s ↦ ((TPlane axes u T) b s).map e.toLinearMap
  let P₁ := fun b s ↦ ((TPlane axes v S) b s).map f.toLinearMap
  let Q₀ := fun d b ↦ ((c d).planes b 0).map
    (mixedStageRelativeEndpointModel G axes u T e d (ψ d) (hu d)).toLinearMap
  let Q₁ := fun d b ↦ ((c d).planes b 0).map
    (mixedStageRelativeEndpointModel G axes v S f d (ψ d) (hv d)).toLinearMap
  let Ω₀ := (modelSymplecticForm (U axes u)).transport e.toLinearEquiv
  let Ω₁ := (modelSymplecticForm (U axes v)).transport f.toLinearEquiv
  have M₀ : StripEuclideanEndModel Ω₀ δ P₀ Q₀ := ⟨hLag₀,hProj₀,κ,hκ,hC₀,hs₀.1.mp hF₀⟩
  have M₁ : StripEuclideanEndModel Ω₁ δ P₁ Q₁ := ⟨hLag₁,hProj₁,κ,hκ,hC₁,hs₁.1.mp hF₁⟩
  let raw (d b : Bool) := (c d).planes b 0
  have hSign := mixedStageRelativeEuclidean_index_eq_native G φ axes u v T S e f he hf heΩ hfΩ
    hH hT hS ψ hu hv raw Ω₀ Ω₁ hΩ₀ hΩ₁ hComp₀ hComp₁ hδ hδε M₀ M₁ hQLag₀ hQLag₁ hTrans hInv
  exact (congrArg₂ (fun x y : ℤ ↦ x - y) hs₀.2.1.symm hs₁.2.1.symm).trans hSign

end JainFirst.Pairwise
