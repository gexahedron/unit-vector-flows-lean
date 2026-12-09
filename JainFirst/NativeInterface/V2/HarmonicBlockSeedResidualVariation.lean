module

public import JainFirst.NativeInterface.V2.HarmonicSourceInterior
public import JainFirst.NativeInterface.V2.BlockPolygonSobolev
public import JainFirst.Floer.ConsecutiveBlockSeedLinear
public import JainFirst.Floer.ConsecutiveBlockSeedGeometry
public import JainFirst.Floer.PolygonHamiltonianDirection
import all JainFirst.Floer.PolygonHamiltonianDirection
import all TauCeti.Geometry.Symplectic.Hamiltonian.Manifold

/-! The physical seed derivative in the exact harmonic cylindrical source frame. -/

open Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}

variable (G : Geometry (form := form) L)
  (r : ℕ) (η κ : ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 v))
  (hκ : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ κ p.1 p.2 v))

/-- The genuine affine family in the seed covector, on the same Floer data. -/
def blockSeedVariationGeometry (s : ℝ) : Geometry (form := form) L :=
  blockSeedFloerGeometry r (fun z x ↦ η z x + s • κ z x)
    (fun v ↦ by
      simp only [add_apply,smul_apply,smul_eq_mul]
      exact (hη v).add (contMDiff_const.mul (hκ v))) G

variable {n : ℕ} (X : Fin (n+1) → O) (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)

local notation "A" => harmonicNormalizedSource hn d₀
local notation "S" => harmonicPolygonSobolevData d₀.val hn δ
local notation "B" => (Fin (n-2) → ℝ)
local notation "Family" => blockSeedVariationGeometry G r η κ hη hκ

/-- Both Hamiltonian contractions in the physical cylindrical residual are
differentiated in the actual seed line, with the original source direction. -/
theorem hasDerivAt_harmonicBlockSeedResidual
    {p : B} (hp : p ∈ (A).transportParameters) (u : ℂ → M)
    {w : ℂ} (hw : w ∈ d₀.val.surface) (t : ℝ) :
    let d := (A).domain p
    let τ := (A).discTransport p
    let z := τ w
    let a := polygonSourceDirection (S) d₀.val τ w
    let Xκ (v : ℂ) : E := form.hamiltonianVectorField (fun x ↦ blockSeedHamiltonian r κ d z x v) (u z)
    let Jz : E →L[ℝ] E := ((G.polygonData n X d).complexStructure z).toEndomorphism (u z)
    HasDerivAt
      (fun s : ℝ ↦ (cylindricalPolygonResidual (S) d₀.val (((Family) s).polygonData n X d) τ u w : E))
      (Jz (Xκ a) - Xκ (Complex.I * a)) t := by
  dsimp only
  let d := (A).domain p
  let τ := (A).discTransport p
  let z := τ w
  let a := polygonSourceDirection (S) d₀.val τ w
  let Q (s : ℝ) := ((Family) s).polygonData n X d
  let Q₀ := (blockSeedFloerGeometry r η hη G).polygonData n X d
  let Jz : E →L[ℝ] E := ((G.polygonData n X d).complexStructure z).toEndomorphism (u z)
  let K (v : ℂ) : M → ℝ := fun x ↦ blockSeedHamiltonian r κ d z x v
  let V (v : ℂ) : E := form.hamiltonianVectorField (K v) (u z)
  let V₀ (v : ℂ) : E := form.hamiltonianVectorField (fun x ↦ Q₀.hamiltonianForm z x v) (u z)
  have hz : z ∈ d.surface := (harmonicNormalizedSource_transport_realized hn d₀ hp).1.1 hw
  have hK (v : ℂ) : MDifferentiableAt I 𝓘(ℝ) (K v) (u z) := by
    have h := (blockSeedHamiltonian_smooth r κ hκ d v).comp (I := I) (s := univ)
      (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun x _ ↦ show (z,x) ∈ d.surface ×ˢ (univ : Set M) from ⟨hz,mem_univ x⟩)
    exact (contMDiffOn_univ.1 h).mdifferentiableAt (by simp)
  have hForm (s : ℝ) (v : ℂ) : (fun x ↦ (Q s).hamiltonianForm z x v) =
      (fun x ↦ Q₀.hamiltonianForm z x v) + s • K v := by
    funext x
    unfold Q Q₀ blockSeedVariationGeometry
    simp only [Pi.add_apply,Pi.smul_apply]
    rw [blockSeedFloerGeometry_stable_form _ _ _ G hn X d z x,
      blockSeedFloerGeometry_stable_form _ _ _ G hn X d z x,
      blockSeedHamiltonian_add_smul]
    simp only [add_apply,smul_apply,K]
    abel
  have hV (s : ℝ) (v : ℂ) : (form.hamiltonianVectorField (fun x ↦ (Q s).hamiltonianForm z x v) (u z) : E) =
      V₀ v + s • V v := by
    rw [hForm s v]
    exact form.hamiltonianVectorField_add_smul
      (PolygonData.hamiltonianForm_mdifferentiableAt Q₀ hz v (u z)) (hK v) s
  have hJ (s : ℝ) : (Q s).complexStructure z = (G.polygonData n X d).complexStructure z := by
    unfold Q blockSeedVariationGeometry
    rw [blockSeedFloerGeometry_structure]
  have hJ₀ : Q₀.complexStructure z = (G.polygonData n X d).complexStructure z := by
    unfold Q₀
    rw [blockSeedFloerGeometry_structure]
  let du : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ,ℂ) I u z
  let w₀ : E := Q₀.residualAlong u z a
  let D := Jz (V a) - V (Complex.I * a)
  have hExact (s : ℝ) : ((Q s).residualAlong u z a : E) = w₀ + s • D := by
    dsimp only [w₀,D]
    simp only [PolygonData.residualAlong,PolygonData.derivative_eq_mfderiv_sub_hamiltonianForm _ _ hz,hJ,hJ₀,hV]
    change du (Complex.I*a) - (V₀ (Complex.I*a) + s • V (Complex.I*a)) -
        Jz (du a - (V₀ a + s • V a)) =
      (du (Complex.I*a) - V₀ (Complex.I*a) -
        Jz (du a - V₀ a)) + s • (Jz (V a) - V (Complex.I*a))
    simp only [map_sub,map_add,map_smul,smul_sub]
    abel
  have hD : HasDerivAt (fun s : ℝ ↦ w₀ + s • D) D t := by
    simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const D).const_add w₀)
  exact hD.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hExact s)

end JainFirst.NativeInterface.V2
