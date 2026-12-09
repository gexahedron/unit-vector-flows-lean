module

public import JainFirst.NativeInterface.PolygonCylindricalResidual
public import JainFirst.NativeInterface.PolygonEndResidual

/-! A fixed reference solution has zero residual throughout each transported
collar for every nearby domain with the same actual prescribed end data. -/

@[expose] public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d e : Domain n} {L : O → Set M}

/-- The zeroth residual from varying only the domain is zero on every collar
where the transport identifies the original and the moved physical end charts. -/
theorem cylindricalPolygonResidual_transport_reference_zero_end
    (D : Geometry (form := form) L) (hD : D.MatchesEnds)
    (X : Fin (n + 1) → O) {S : SobolevData} {δ : ℝ}
    (hC : CylindricalOnEnds (D.polygonData n X d) S δ)
    (u : ℂ → M) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ u d.surface)
    (huZero : PerturbedCR (D.polygonData n X d) u) {τ σ : ℂ → ℂ}
    (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hInvMaps : MapsTo σ e.surface d.surface) (hInv : LeftInvOn σ τ d.surface)
    (i : Fin (n + 1)) {z : ℝ × ℝ}
    (hz : z ∈ interior (Floer.endHalfStrip (decide (i = 0))))
    (hTransport : τ ∘ ((D.polygonData n X d).endChart i).toFun =ᶠ[𝓝 z]
      ((D.polygonData n X e).endChart i).toFun) :
    cylindricalPolygonResidual S d (D.polygonData n X e) τ (u ∘ σ)
      (((D.polygonData n X d).endChart i).toFun z) = 0 := by
  let P := D.polygonData n X d
  let Q := D.polygonData n X e
  let a := (P.endChart i).toFun
  let b := (Q.endChart i).toFun
  let A := D.stripDataAtEnd X i
  let v := u ∘ σ
  have hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v e.surface := hu.comp hσ.contMDiffOn hInvMaps
  have hMaps : v ∘ b =ᶠ[𝓝 z] u ∘ a := by
    filter_upwards [hTransport, mem_interior_iff_mem_nhds.1 hz] with w hw hwU
    have he : τ (a w) = b w := hw
    exact congrArg u (congrArg σ he.symm |>.trans (hInv ((P.endChart i).mapsTo_surface hwU)))
  have hbase : v (b z) = u (a z) := hMaps.self_of_nhds
  let D₀ (ξ : ℂ → M) (g : ℝ × ℝ → ℂ) (w : ℝ × ℝ) : E :=
    Floer.FloerGeometry.polygonEndMapDerivative (I := I) ξ g z w
  have hder (w : ℝ × ℝ) : D₀ v b w = D₀ u a w := by
    exact DFunLike.congr_fun (hMaps.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := I)) w
  let H (x : M) : E := form.hamiltonianVectorField (fun p ↦ A.hamiltonian (z.2, p)) x
  let J (x : M) : E →L[ℝ] E := A.complexStructure.tangentEndomorphism (z.2, x)
  have hPZero : P.residualAlong u (a z) (fderiv ℝ a z (1, 0)) = 0 := by
    have h := huZero (a z) ((P.endChart i).mapsTo_interior _ hz)
    rw [P.residualAlong_eq_crDirectionChange, P.residualAlong_one, sub_eq_zero.mpr h, map_zero]
  have hModel : D₀ u a (0, 1) - H (u (a z)) - J (u (a z)) (D₀ u a (1, 0)) = 0 :=
    (D.residualAlong_endChart_eq hD X d u hu i hz).symm.trans hPZero
  have hQZero : Q.residualAlong v (b z) (fderiv ℝ b z (1, 0)) = 0 := by
    rw [D.residualAlong_endChart_eq hD X e v hv i hz]
    change D₀ v b (0, 1) - H (v (b z)) - J (v (b z)) (D₀ v b (1, 0)) = 0
    rw [hder, hder, hbase]
    exact hModel
  change cylindricalPolygonResidual S d Q τ v (a z) = 0
  rw [cylindricalPolygonResidual, polygonSourceDirection_end P Q hC hτ i hz hTransport,
    show τ (a z) = b z from hTransport.self_of_nhds]
  exact hQZero

end JainFirst.NativeInterface
