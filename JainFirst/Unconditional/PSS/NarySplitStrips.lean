module

public import JainFirst.Unconditional.PSS.NarySplitChords
public import JainFirst.Floer.HamiltonianStationaryStrip
public import JainFirst.Floer.StripDensityBeforeEnergy
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips

/-!
# Block-split strip data on a finite sphere product: actual strips

For literal strip data `P` on `Δ → UnitSphere` whose Hamiltonian is the sum of factor
Hamiltonians over the blocks of `ι : (Σ v, κ v) ≃ Δ` and whose time-dependent structure is
block diagonal (`hJ`), an actual Floer strip of `P` is the same as a family of actual Floer
strips of the factor data, one per block:

* `blockStrip`: restriction of an actual strip to a block is an actual factor strip
  (equation, boundary, smoothness, and finite energy by domination);
* `assembleStrip`: a family of actual factor strips assembles to an actual strip;
* `blockStripHomeomorph`: the two are inverse homeomorphisms for the native compact-open
  topologies (product topology on the family);
* `nonstationary_iff_exists_block`: a strip moves iff some block moves.

This is the `n`-ary analogue of `JainFirst.Floer.SplitProduct.stripHomeomorph` on the literal
pi-type ambient (no reidentification with an iterated binary product).
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.PSS

open JainFirst.Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Square" => ChordInterval × ChordInterval

variable {V : Type} [Fintype V] {κ : V → Type} [∀ v, Fintype (κ v)] {Δ : Type} [Fintype Δ]
  (ι : (Σ v, κ v) ≃ Δ)

/-! ### Maps on the compactified square -/

/-- Restriction of a compactified strip map to a block. -/
def blockMapC (v : V) (f : C(Square, Δ → UnitSphere)) : C(Square, κ v → UnitSphere) :=
  (blockRestrictC ι v).comp f

/-- Assembly of a family of compactified block maps. -/
def assembleMapC (m : ∀ v, C(Square, κ v → UnitSphere)) : C(Square, Δ → UnitSphere) :=
  ⟨fun q ↦ blockAssemble ι (fun v ↦ m v q),
    continuous_pi fun d ↦ (continuous_apply (ι.symm d).2).comp (m (ι.symm d).1).continuous⟩

theorem blockMapC_assemble (m : ∀ v, C(Square, κ v → UnitSphere)) (v : V) :
    blockMapC ι v (assembleMapC ι m) = m v := by
  ext q : 1
  exact blockRestrict_assemble ι (fun v ↦ m v q) v

theorem assembleMapC_block (f : C(Square, Δ → UnitSphere)) :
    assembleMapC ι (fun v ↦ blockMapC ι v f) = f := by
  ext q : 1
  exact blockAssemble_restrict ι (f q)

theorem stripMap_mdifferentiableAt {κ' : Type} [Fintype κ']
    {f : C(Square, κ' → UnitSphere)}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel κ') ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (sphereProductModel κ') (stripMap f) z := by
  have ho : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hd : MDifferentiableOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel κ') (stripMap f) openStrip :=
    (hf.mono fun _ h ↦ Ioo_subset_Icc_self h).mdifferentiableOn (by simp)
  exact hd.mdifferentiableAt (ho.mem_nhds hz)

theorem blockMapC_smooth (v : V) {f : C(Square, Δ → UnitSphere)}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) ∞ (stripMap f) closedStrip) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (κ v)) ∞ (stripMap (blockMapC ι v f))
      closedStrip :=
  (contMDiff_blockRestrict ι v).comp_contMDiffOn hf

theorem assembleMapC_smooth {m : ∀ v, C(Square, κ v → UnitSphere)}
    (hm : ∀ v, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (κ v)) ∞ (stripMap (m v))
      closedStrip) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) ∞ (stripMap (assembleMapC ι m))
      closedStrip := by
  refine contMDiffOn_pi_iff.2 fun d ↦ ?_
  exact contMDiff_apply.comp_contMDiffOn (hm (ι.symm d).1)

theorem mfderiv_stripMap_blockMap_apply (v : V) {f : C(Square, Δ → UnitSphere)}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (κ v)) (stripMap (blockMapC ι v f)) z w =
      fun i ↦ mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) (stripMap f) z w (ι ⟨v, i⟩) := by
  have hcomp : stripMap (blockMapC ι v f) = blockRestrict ι v ∘ stripMap f := rfl
  rw [hcomp, mfderiv_comp_apply z ((contMDiff_blockRestrict ι v).mdifferentiable (by simp) _)
    (stripMap_mdifferentiableAt hf hz), mfderiv_blockRestrict_apply]

section Data

variable (A : ∀ v, StripData (sphereProductForm (κ v))) (P : StripData (sphereProductForm Δ))
  {c : ℝ} (hH : ∀ t x, P.hamiltonian (t, x) = c + ∑ v, (A v).hamiltonian (t, blockRestrict ι v x))
  (hJ : ∀ (t : ℝ) (x : Δ → UnitSphere) (w : TangentSpace (sphereProductModel Δ) x) (v : V)
    (i : κ v), P.complexStructure.tangentEndomorphism (t, x) w (ι ⟨v, i⟩) =
      (A v).complexStructure.tangentEndomorphism (t, blockRestrict ι v x)
        (fun j ↦ w (ι ⟨v, j⟩)) i)

include hH in
theorem stripTimeDerivative_blockMap (v : V) {f : C(Square, Δ → UnitSphere)}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripTimeDerivative (A v) (blockMapC ι v f) z =
      fun i ↦ stripTimeDerivative P f z (ι ⟨v, i⟩) := by
  unfold stripTimeDerivative
  rw [mfderiv_stripMap_blockMap_apply ι v hf hz]
  funext i
  exact congrArg (HSub.hSub (mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) (stripMap f) z (0, 1)
    (ι ⟨v, i⟩) : EuclideanSpace ℝ (Fin 2)))
    (stripData_hamiltonianVectorField_blocks ι A P hH z.2 (stripMap f z) v i).symm

include hH in
/-- The literal product density is the sum of the block densities. -/
theorem stripDensity_blocks {f : C(Square, Δ → UnitSphere)}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    stripDensity P f z = ∑ v, stripDensity (A v) (blockMapC ι v f) z := by
  unfold stripDensity
  rw [sphereProductForm_eval_blocks ι]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [mfderiv_stripMap_blockMap_apply ι v hf hz, stripTimeDerivative_blockMap ι A P hH v hf hz]
  rfl

include hH hJ in
/-- For block-split data the literal Floer equation is the family of block equations. -/
theorem stripEquation_blocks_iff {f : C(Square, Δ → UnitSphere)}
    (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) ∞ (stripMap f) closedStrip)
    {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) (stripMap f) z (1, 0) +
      P.complexStructure.tangentEndomorphism (z.2, stripMap f z)
        (stripTimeDerivative P f z) = 0) ↔
    ∀ v, mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (κ v)) (stripMap (blockMapC ι v f)) z (1, 0) +
      (A v).complexStructure.tangentEndomorphism (z.2, stripMap (blockMapC ι v f) z)
        (stripTimeDerivative (A v) (blockMapC ι v f) z) = 0 := by
  have hcomp : ∀ v i, (mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (κ v))
      (stripMap (blockMapC ι v f)) z (1, 0) +
      (A v).complexStructure.tangentEndomorphism (z.2, stripMap (blockMapC ι v f) z)
        (stripTimeDerivative (A v) (blockMapC ι v f) z) : κ v → EuclideanSpace ℝ (Fin 2)) i =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) (stripMap f) z (1, 0) +
      P.complexStructure.tangentEndomorphism (z.2, stripMap f z)
        (stripTimeDerivative P f z) : Δ → EuclideanSpace ℝ (Fin 2)) (ι ⟨v, i⟩) := by
    intro v i
    rw [mfderiv_stripMap_blockMap_apply ι v hf hz, stripTimeDerivative_blockMap ι A P hH v hf hz]
    exact congrArg (HAdd.hAdd (mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel Δ) (stripMap f) z (1, 0)
      (ι ⟨v, i⟩) : EuclideanSpace ℝ (Fin 2)))
      (hJ z.2 (stripMap f z) (stripTimeDerivative P f z) v i).symm
  constructor
  · intro h v
    funext i
    rw [hcomp v i, h]
    rfl
  · intro h
    funext d
    obtain ⟨⟨v, i⟩, rfl⟩ := ι.surjective d
    rw [← hcomp v i, h v]
    rfl

variable {L₀ L₁ : Set (Δ → UnitSphere)} {T₀ T₁ : ∀ v, Set (κ v → UnitSphere)}
  (hL₀ : ∀ x, x ∈ L₀ ↔ ∀ v, blockRestrict ι v x ∈ T₀ v)
  (hL₁ : ∀ x, x ∈ L₁ ↔ ∀ v, blockRestrict ι v x ∈ T₁ v)
  {x y : HamiltonianChord P L₀ L₁}

local notation "cr" => chordRestrict ι A P hH hL₀ hL₁

/-! ### Strips -/

omit [Fintype V] [∀ v, Fintype (κ v)] [Fintype Δ] in
/-- Strips are determined by their compactified maps. -/
theorem strip_ext_map {κ' : Type} [Fintype κ'] {B : StripData (sphereProductForm κ')}
    {K₀ K₁ : Set (κ' → UnitSphere)} {a b : HamiltonianChord B K₀ K₁} {u w : Strip B a b}
    (h : u.map = w.map) : u = w := by
  cases u
  cases w
  cases h
  rfl

include hJ in
/-- Restriction of an actual product strip to a block is an actual factor strip. -/
def blockStrip (v : V) (u : Strip P x y) : Strip (A v) (cr v x) (cr v y) where
  map := blockMapC ι v u.map
  atOutput t := congrArg (blockRestrict ι v) (u.atOutput t)
  atInput t := congrArg (blockRestrict ι v) (u.atInput t)
  atLower s := (hL₀ _).1 (u.atLower s) v
  atUpper s := (hL₁ _).1 (u.atUpper s) v
  smooth := blockMapC_smooth ι v u.smooth
  equation z hz := (stripEquation_blocks_iff ι A P hH hJ u.smooth hz).1 (u.equation z hz) v
  finiteEnergy := by
    have hopen : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
    have hEq := fun z hz ↦ (stripEquation_blocks_iff ι A P hH hJ u.smooth hz).1 (u.equation z hz)
    have hnonneg (w : V) (z : ℝ × ℝ) (hz : z ∈ openStrip) :
        0 ≤ stripDensity (A w) (blockMapC ι w u.map) z :=
      stripDensity_nonneg_of_equation (A w) _ z (hEq z hz w)
    have hcont := stripDensity_continuousOn_of_equation (A v) (blockMapC ι v u.map)
      (blockMapC_smooth ι v u.smooth) (fun z hz ↦ hEq z hz v)
    refine u.finiteEnergy.mono_nonneg (hcont.aestronglyMeasurable hopen.measurableSet)
      (ae_restrict_of_forall_mem hopen.measurableSet (hnonneg v)) ?_
    apply ae_restrict_of_forall_mem hopen.measurableSet
    intro z hz
    rw [stripDensity_blocks ι A P hH u.smooth hz]
    exact Finset.single_le_sum (f := fun w ↦ stripDensity (A w) (blockMapC ι w u.map) z)
      (fun w _ ↦ hnonneg w z hz) (Finset.mem_univ v)

theorem blockStrip_map (v : V) (u : Strip P x y) :
    (blockStrip ι A P hH hJ hL₀ hL₁ v u).map = blockMapC ι v u.map := rfl

include hJ in
/-- A family of actual factor strips assembles to an actual product strip. -/
def assembleStrip (b : ∀ v, Strip (A v) (cr v x) (cr v y)) : Strip P x y where
  map := assembleMapC ι fun v ↦ (b v).map
  atOutput t := by
    change blockAssemble ι (fun v ↦ (b v).map (chordStart, t)) = y.val t
    simp_rw [(b _).atOutput t]
    exact blockAssemble_restrict ι (y.val t)
  atInput t := by
    change blockAssemble ι (fun v ↦ (b v).map (chordFinish, t)) = x.val t
    simp_rw [(b _).atInput t]
    exact blockAssemble_restrict ι (x.val t)
  atLower s := (hL₀ _).2 fun v ↦ by
    change blockRestrict ι v (blockAssemble ι (fun v ↦ (b v).map (s, chordStart))) ∈ T₀ v
    rw [blockRestrict_assemble]
    exact (b v).atLower s
  atUpper s := (hL₁ _).2 fun v ↦ by
    change blockRestrict ι v (blockAssemble ι (fun v ↦ (b v).map (s, chordFinish))) ∈ T₁ v
    rw [blockRestrict_assemble]
    exact (b v).atUpper s
  smooth := assembleMapC_smooth ι fun v ↦ (b v).smooth
  equation z hz := by
    refine (stripEquation_blocks_iff ι A P hH hJ (assembleMapC_smooth ι fun v ↦ (b v).smooth)
      hz).2 fun v ↦ ?_
    rw [blockMapC_assemble]
    exact (b v).equation z hz
  finiteEnergy := by
    have hopen : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
    have hsum : IntegrableOn (fun z ↦ ∑ v, stripDensity (A v) (b v).map z) openStrip :=
      integrable_finsetSum Finset.univ fun v _ ↦ (b v).finiteEnergy
    refine hsum.congr_fun (fun z hz ↦ ?_) hopen.measurableSet
    rw [stripDensity_blocks ι A P hH (assembleMapC_smooth ι fun v ↦ (b v).smooth) hz]
    simp_rw [blockMapC_assemble]

theorem assembleStrip_map (b : ∀ v, Strip (A v) (cr v x) (cr v y)) :
    (assembleStrip ι A P hH hJ hL₀ hL₁ b).map = assembleMapC ι fun v ↦ (b v).map := rfl

/-- **Actual strips of block-split data are families of actual factor strips.** -/
def blockStripEquiv : Strip P x y ≃ ∀ v, Strip (A v) (cr v x) (cr v y) where
  toFun u v := blockStrip ι A P hH hJ hL₀ hL₁ v u
  invFun b := assembleStrip ι A P hH hJ hL₀ hL₁ b
  left_inv u := strip_ext_map (assembleMapC_block ι u.map)
  right_inv b := funext fun v ↦ strip_ext_map (blockMapC_assemble ι (fun v ↦ (b v).map) v)

/-- The equivalence is a homeomorphism for the native compact-open topologies. -/
def blockStripHomeomorph : Strip P x y ≃ₜ ∀ v, Strip (A v) (cr v x) (cr v y) where
  toEquiv := blockStripEquiv ι A P hH hJ hL₀ hL₁
  continuous_toFun := by
    refine continuous_pi fun v ↦ ?_
    apply continuous_induced_rng.2
    exact (ContinuousMap.continuous_postcomp (blockRestrictC ι v)).comp continuous_induced_dom
  continuous_invFun := by
    apply continuous_induced_rng.2
    change Continuous fun b : (∀ v, Strip (A v) (cr v x) (cr v y)) ↦
      assembleMapC ι fun v ↦ (b v).map
    apply ContinuousMap.continuous_of_continuous_uncurry
    refine continuous_pi fun d ↦ ?_
    have hm : Continuous fun b : (∀ v, Strip (A v) (cr v x) (cr v y)) ↦ (b (ι.symm d).1).map :=
      continuous_induced_dom.comp (continuous_apply (ι.symm d).1)
    exact (continuous_apply (ι.symm d).2).comp
      (continuous_eval.comp ((hm.comp continuous_fst).prodMk continuous_snd))

theorem blockStripHomeomorph_apply (u : Strip P x y) (v : V) :
    blockStripHomeomorph ι A P hH hJ hL₀ hL₁ u v = blockStrip ι A P hH hJ hL₀ hL₁ v u := rfl

theorem blockStripHomeomorph_symm_apply (b : ∀ v, Strip (A v) (cr v x) (cr v y)) :
    (blockStripHomeomorph ι A P hH hJ hL₀ hL₁).symm b = assembleStrip ι A P hH hJ hL₀ hL₁ b :=
  rfl

/-- A product strip moves precisely when some block moves. -/
theorem nonstationary_iff_exists_block (u : Strip P x y) :
    u.Nonstationary ↔ ∃ v, (blockStrip ι A P hH hJ hL₀ hL₁ v u).Nonstationary := by
  constructor
  · rintro ⟨s, s', t, h⟩
    by_contra hall
    push Not at hall
    apply h
    funext d
    obtain ⟨⟨v, i⟩, rfl⟩ := ι.surjective d
    by_contra hd
    exact hall v ⟨s, s', t, fun he ↦ hd (congrFun he i)⟩
  · rintro ⟨v, s, s', t, h⟩
    exact ⟨s, s', t, fun he ↦ h (congrArg (blockRestrict ι v) he)⟩

end Data

end JainFirst.Unconditional.PSS
