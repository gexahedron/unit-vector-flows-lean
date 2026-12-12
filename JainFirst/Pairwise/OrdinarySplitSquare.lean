module

public import JainFirst.Pairwise.SplitSquareAlgebra
public import JainFirst.Pairwise.SplitSquareVertex
public import JainFirst.Pairwise.GraphNativeFiniteCount
public import JainFirst.Pairwise.HamiltonianCoefficientGauge
public import JainFirst.Pairwise.NativeSelectedStageChainClass
import all JainFirst.Floer.StripClassCore
import all JainFirst.Floer.StripQuotientClass
import all JainFirst.Pairwise.NativeGraphModuli
import all JainFirst.Pairwise.NativeCoefficientModuli
import all JainFirst.Pairwise.TrineReindexedModuli
import all JainFirst.Pairwise.TrineReindexedChords
import all JainFirst.Pairwise.GraphBaseStripAssembly
import all JainFirst.Pairwise.GraphNativeCount
import all JainFirst.Pairwise.GraphNativeInsertion
import all JainFirst.Pairwise.GraphInsertedCoefficients
import all JainFirst.Unconditional.PSS.NaryInactiveCount
import all JainFirst.Unconditional.PSS.NaryInactiveIsolation
import all JainFirst.Unconditional.PSS.NarySplitChords

/-!
# The scalar square of the complete split graph count

A single endpoint gauge compares all actual inserted strips with the
vertex product evaluation. Stationary isolation makes every inactive
sector available. The square is taken on the original global chord set.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Manifold Set TauCeti
open scoped BigOperators Manifold Classical

namespace JainFirst.Pairwise.GraphCoefficients

open JainFirst.Analysis Floer Floer.SplitProduct NativeTrineWeights NativeTorusWeights TrineReindex TrineAmbient Unconditional.PSS

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 160000

variable {V E : Type} [Fintype V] [Fintype E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε) (a : HilbertParameters)

local notation "D" => F.data a

variable
    (P : StripData (sphereProductForm (Dart E)))
    (hH : ∀ t x, P.hamiltonian (t,x) =
      0 + ∑ v, (piData (F.data a)).hamiltonian (t,blockRestrict (vertexDartEquiv G φ) v x))
    (hJ : ∀ (t : ℝ) (x : Dart E → UnitSphere)
      (w : TangentSpace (sphereProductModel (Dart E)) x) (v : V) (i : Fin 3),
      P.complexStructure.tangentEndomorphism (t,x) w (vertexDartEquiv G φ ⟨v,i⟩) =
        (piData (F.data a)).complexStructure.tangentEndomorphism
          (t,blockRestrict (vertexDartEquiv G φ) v x)
          (fun j ↦ w (vertexDartEquiv G φ ⟨v,j⟩)) i)

local notation "ι" => vertexDartEquiv G φ
local notation "A" => fun _ : V ↦ piData D
local notation "L" => mem_vertexConstraint_iff G φ
local notation "T" => mem_base_torus G φ
local notation "LocalChord" => HamiltonianChord D (nativeLabels false) (nativeLabels true)
local notation "GlobalChord" => HamiltonianChord P G.vertexConstraint (edgeStage (∅ : Finset E))
local notation "cr" => chordRestrict ι A P hH L T
local notation "Block" => fun _ : V ↦ D
local notation "endOf" => NativeSelectedStageChain.chordEndChain

variable {k : Type} [Field k]

include hH hJ in
private theorem insertion_gauge (f : E → kˣ) :
    ∃ g : GlobalChord → kˣ,
    ∀ (x y : GlobalChord) (v : V) (h : ∀ w, w ≠ v → cr w x = cr w y)
      (q : StripModuli (cr v x) (cr v y)),
      stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q) =
        (g x / g y) * nativeModuliWeight (fun i ↦ (f (φ v i).val.1)⁻¹)
          (moduliHomeomorph D q) := by
  obtain ⟨g,hg⟩ := exists_endpoint_gauge_of_agree_on_closed
    («A» := ↥(PolygonClass (TopCat.of (Ambient E)) (baseLabels G)))
    (B := ↥((polygonComplex (TopCat.of (Ambient E)) (baseLabels G)).X 1))
    (C := Additive kˣ) (Γ := GlobalChord)
    (PolygonClass.boundary (X := TopCat.of (Ambient E)) (baseLabels G)).toAddMonoidHom.toIntLinearMap
    (vertexProductEvaluation G φ f).toAddMonoidHom.toIntLinearMap
    (baseEvaluation G φ f).toAddMonoidHom.toIntLinearMap
    (fun x : GlobalChord ↦ endOf x) (baseEvaluation_vertexProduct_closed G φ f)
  refine ⟨fun x ↦ (g x).toMul,?_⟩
  intro x y v h q
  induction q using Quotient.inductionOn with
  | h u =>
    let w := nativeInsertedFamily («D» := Block) v (fun z hz ↦ congrArg (tupleChord D) (h z hz))
      (tupleStrip D u.val)
    let r := (insertRep ι A P hH hJ L T v h u).val
    have hc : r.polygonClass = assembledStripClass G φ w := by
      have hm : r.map = assembledVertexSquare G φ (fun i ↦ (w i).map) :=
        insertRep_vertex_map G φ Block P hH hJ v h u
      rw [r.polygonClass_eq_signedSquareClass]
      unfold assembledStripClass assembledSquareClass
      congr 1
    have hb := NativeSelectedStageChain.strip_boundary r
    rw [hc] at hb
    have he : baseEvaluation G φ f (assembledStripClass G φ w) =
        g x - g y + vertexProductEvaluation G φ f (assembledStripClass G φ w) :=
      sub_eq_iff_eq_add.mp (hg x y (assembledStripClass G φ w) hb)
    change stageStripWeight G φ f r = _ * nativeStripWeight _ (tupleStrip D u.val)
    change (baseEvaluation G φ f r.polygonClass).toMul = _
    rw [hc,he]
    change (g x).toMul / (g y).toMul *
      (vertexProductEvaluation G φ f (assembledStripClass G φ w)).toMul = _
    rw [vertexProductEvaluation_assembledStripClass]
    exact congrArg (fun z ↦ ((g x).toMul / (g y).toMul) * z)
      (nativeInsertedFamily_weight_product G φ v
        (fun z hz ↦ congrArg (tupleChord D) (h z hz)) f (tupleStrip D u.val))

variable (hε : 0 < ε) (hπ : ε < Real.pi)
  [rigid : ∀ input output : HamiltonianChord (F.data a) (nativeLabels false) (nativeLabels true), Fintype (IsolatedStrip input output)]

/-- Square the full ordinary base matrix on its own chord set. The diagonal
coefficient at each vertex uses the input and output labelled (false,false)
by that same vertex's complete height equivalence. -/
theorem nativeBaseCounts_split_square [CharP k 2]
    (chords : Fintype LocalChord)
    (hParity : ∀ input output : LocalChord, IsolatedStrip input output →
      trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm input) =
        trineHeightChordDegree ε hε hπ (F.height a) (nativeLabelChordEquiv.symm output) + 1)
    (f : E → kˣ) :
    let C := nativeBaseCounts G φ Block P hH hJ (fun _ ↦ chords) (fun _ ↦ rigid)
    let M (v : V) := nativeHeightFiniteMatrix ε D (F.height a)
      (fun i ↦ (f (φ v i).val.1)⁻¹)
    C.matrixOver f * C.matrixOver f =
      (∑ v, (M v * M v) (false,false) (false,false)) • (1 : Matrix C.Gen C.Gen k) := by
  intro C M
  let : Fintype GlobalChord := C.chords
  let γ := nativeHeightFourChordEquiv ε D (F.height a) hε hπ
  let e₀ := (chordEquiv D).trans γ.symm
  let e : GlobalChord ≃ (V → Bool × Bool) :=
    (blockChordEquiv ι A P hH L T).trans (Equiv.piCongrRight fun _ ↦ e₀)
  have he (x : GlobalChord) (v : V) : e x v = e₀ (cr v x) := rfl
  have hc (x : GlobalChord) (v : V) :
      nativeHeightFourChord ε D (F.height a) (e x v) = tupleChord D (cr v x) :=
    γ.apply_symm_apply _
  obtain ⟨g,hg⟩ := insertion_gauge G φ F a P hH hJ f
  have hD (y x : GlobalChord) :
      C.matrixOver f y x = (↑(g x / g y) : k) * ∑ v, SplitSquare.factor e v (M v) y x := by
    let : Fintype (IsolatedStrip x y) := C.rigid x y
    let : ∀ v, Fintype (IsolatedStrip (cr v x) (cr v y)) := fun v ↦
      Fintype.ofEquiv _ (isolatedStripHomeomorph D).symm.toEquiv
    let : Fintype (NaryInactiveRigid ι A P hH L T (x := x) (y := y)) := by
      unfold NaryInactiveRigid
      infer_instance
    change (∑ q : IsolatedStrip x y, (stageModuliWeight G φ f q.val : k)) = _
    rw [← (narySplitInactiveRigidEquiv ι A P hH hJ L T (x := x) (y := y)).symm.sum_comp]
    simp only [NaryInactiveRigid, Fintype.sum_sigma, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hiff : (∀ w, w ≠ v → e x w = e y w) ↔
        (∀ w, w ≠ v → cr w x = cr w y) := by
      simp only [he, e₀.apply_eq_iff_eq]
    simp only [SplitSquare.factor, Matrix.of_apply, hiff]
    by_cases h : ∀ w, w ≠ v → cr w x = cr w y
    · have ho : inactiveOpen ι A P hH L T v h := by
        intro w hw
        exact isOpen_singleton_stationaryStripOfEq
          (selectedHeight_stationary_open F a hε hπ (cr w x)) (h w hw)
      rw [ite_eq_left h, Finset.sum_eq_single (PLift.up h)]
      · rw [Finset.sum_eq_single (PLift.up ho)]
        · change (∑ q : IsolatedStrip (cr v x) (cr v y),
            (stageModuliWeight G φ f (insertModuli ι A P hH hJ L T v h q.val) : k)) =
            _ * nativeHeightFiniteCount D (fun i ↦ (f (φ v i).val.1)⁻¹)
              (nativeHeightFourChord ε D (F.height a) (e x v))
              (nativeHeightFourChord ε D (F.height a) (e y v))
          rw [hc, hc]
          unfold nativeHeightFiniteCount
          rw [← (isolatedStripHomeomorph (x := cr v x) (y := cr v y) D).toEquiv.sum_comp,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hg, Units.val_mul]
          rfl
        · intro z _ hz
          exact (hz (Subsingleton.elim _ _)).elim
        · exact fun hn ↦ (hn (Finset.mem_univ _)).elim
      · intro z _ hz
        exact (hz (Subsingleton.elim _ _)).elim
      · exact fun hn ↦ (hn (Finset.mem_univ _)).elim
    · rw [ite_eq_right h, mul_zero]
      exact Finset.sum_eq_zero fun z _ ↦ (h z.down).elim
  have hM (v : V) := selectedHeight_scalar_square F a hε hπ hParity
    (fun i ↦ (f (φ v i).val.1)⁻¹)
  have hs := SplitSquare.square_of_factors e (C.matrixOver f) M
    (fun v ↦ (M v * M v) (false,false) (false,false)) g (by
      intro v y x
      have hm := hM v y x
      dsimp only at hm
      by_cases h : y = x
      · rw [ite_eq_left h] at hm ⊢
        exact hm
      · rw [ite_eq_right h] at hm ⊢
        exact hm) hD
  ext y x
  rw [hs, Matrix.smul_apply, Matrix.one_apply]
  by_cases hy : y = x <;> simp [hy]

end JainFirst.Pairwise.GraphCoefficients
