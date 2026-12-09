module

public import JainFirst.Floer.GeometricCounts
public import JainFirst.Floer.SplitProductGrading
public import JainFirst.Floer.SplitProductGenerators
public import JainFirst.Floer.SplitProductIndex
public import JainFirst.Floer.SplitProductWeights
import all JainFirst.Floer.GeometricCounts
import all JainFirst.FloerCountData

/-!
# The corrected split product differential for geometric unary counts

The coefficients here count the actual `FloerGeometry.Rigid` spaces and use their
actual `moduliClass` labels. The generator identification is the proved Hamiltonian
chord equivalence, not a freely supplied vector-space identification.

The conditional theorem states its remaining inputs explicitly: finite rigid spaces,
a rigid correspondence with stationary inactive chords, projected class compatibility,
and compatible open-end normalization of the product character. No count identity,
tensor differential equation, or cohomology equivalence is assumed.

The index arguments in `SplitProductIndex` and the actual equation/energy calculation
in `SplitProductStrips` supply parts of the eventual geometric correspondence. The
Fredholm/index realization, regularity at stationary chords, and comparison between
isolated polygon moduli and index-one strip translation classes are still open.
-/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators ContDiff Manifold TensorProduct Classical

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.SplitProduct

section Discrete

variable {G H : Type*} {A : G → G → Type*} {B : H → H → Type*}

/-- Index additivity and the stationary-chord identifications construct the discrete
rigid correspondence. The indices are those of parametrized strips. -/
@[expose]
def rigidPairEquiv_of_index (a : ∀ x y, A x y → ℤ) (b : ∀ x y, B x y → ℤ)
    (ha : ∀ x y u, 0 ≤ a x y u) (hb : ∀ x y v, 0 ≤ b x y v)
    (za : ∀ x y, {u : A x y // a x y u = 0} ≃ PLift (x = y))
    (zb : ∀ x y, {v : B x y // b x y v = 0} ≃ PLift (x = y)) (x y : G × H) :
    {uv : A x.1 y.1 × B x.2 y.2 // a x.1 y.1 uv.1 + b x.2 y.2 uv.2 = 1} ≃
      RigidPair (fun s t ↦ {u : A s t // a s t u = 1})
        (fun s t ↦ {v : B s t // b s t v = 1}) x y :=
  (indexOneEquiv (a x.1 y.1) (b x.2 y.2) (ha x.1 y.1) (hb x.2 y.2)).trans
    (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) (zb x.2 y.2))
      (Equiv.prodCongr (za x.1 y.1) (Equiv.refl _)))

end Discrete

section Unary

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  {L : O → Set M} (D : FloerGeometry (form := form) L) (X Y : O)

/-- The singleton dependent tuple containing the input chord of a unary operation. -/
@[expose]
def unaryInput (x : D.Generators X Y) :
    ∀ i : Fin 1, D.Generators ((![X, Y]) i.castSucc) ((![X, Y]) i.succ) :=
  Fin.snoc (fun i ↦ i.elim0) x

/-- The actual isolated unary polygon moduli with specified input and output chords. -/
abbrev UnaryRigid (x y : D.Generators X Y) :=
  D.Rigid ![X, Y] (unaryInput D X Y x) y

/-- The actual polygon class of an isolated unary solution. -/
def unaryClass (x y : D.Generators X Y) (u : UnaryRigid D X Y x y) :
    ↥(PolygonClass (TopCat.of M) L) :=
  D.moduliClass ![X, Y] (unaryInput D X Y x) y u.val

/-- The actual unary coefficient obtained by finite weighted counting. -/
@[expose]
def unaryCoefficient {k : Type} [CommRing k]
    (w : ↥(PolygonClass (TopCat.of M) L) →+ Additive kˣ)
    [∀ x y, Finite (UnaryRigid D X Y x y)] (x y : D.Generators X Y) : k :=
  weightedCount (unaryClass D X Y x y) (characterValue w)

variable [hfinite : ∀ n (Z : Fin (n + 1) → O)
  (x : ∀ i : Fin n, D.Generators (Z i.castSucc) (Z i.succ))
  (z : D.Generators (Z 0) (Z (Fin.last n))), Finite (D.Rigid Z x z)]

local instance : ∀ x y : D.Generators X Y, Finite (UnaryRigid D X Y x y) :=
  fun x y ↦ hfinite 1 ![X, Y] (unaryInput D X Y x) y

/-- These coefficients are exactly the existing class-refined geometric counts after
the existing coefficient specialization, rather than an independent count table. -/
theorem unaryCoefficient_eq_specialization {k : Type} [Field k] [CharP k 2]
    (w : ↥(PolygonClass (TopCat.of M) L) →+ Additive kˣ)
    (x y : D.Generators X Y) :
    unaryCoefficient D X Y w x y = FloerCountData.weightSpecialization w
      (D.counts.coeff 1 ![X, Y] (unaryInput D X Y x) y) := by
  simp [unaryCoefficient, weightedCount, unaryClass, FloerGeometry.counts,
    countModuli, modTwoClassCount, FloerCountData.weightSpecialization_single,
    characterValue]

end Unary

section Product

variable {E H M F G N O : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  {formA : SmoothTwoForm I M} {formB : SmoothTwoForm J N}
  {LA : O → Set M} {LB : O → Set N}
  (A : FloerGeometry (form := formA) LA) (B : FloerGeometry (form := formB) LB)
  (P : FloerGeometry (form := formA.prod formB) (fun j ↦ LA j ×ˢ LB j)) (X Y : O)
  (hAform : formA.IsNondegenerate) (hBform : formB.IsNondegenerate)
  (hH : ∀ t p, (P.pairData X Y).hamiltonian (t, p) =
    (A.pairData X Y).hamiltonian (t, p.1) + (B.pairData X Y).hamiltonian (t, p.2))

include hAform hBform in
/-- Choose the sum parity on an actual product geometry. All auxiliary geometric data
come from `P`; the parity is constructed from the proved chord projection bijection. -/
@[expose]
def withProductParity
    (hAll : ∀ U V t p, (P.pairData U V).hamiltonian (t, p) =
      (A.pairData U V).hamiltonian (t, p.1) + (B.pairData U V).hamiltonian (t, p.2)) :
    FloerGeometry (form := formA.prod formB) (fun j ↦ LA j ×ˢ LB j) where
  pairData := P.pairData
  polygonData := P.polygonData
  expand := P.expand
  degree U V := chordParity (A.pairData U V) (B.pairData U V) (P.pairData U V)
    hAform hBform (hAll U V) (A.degree U V) (B.degree U V)

/-- The degree assignment on the constructed product geometry is precisely paired parity. -/
theorem withProductParity_degree
    (hAll : ∀ U V t p, (P.pairData U V).hamiltonian (t, p) =
      (A.pairData U V).hamiltonian (t, p.1) + (B.pairData U V).hamiltonian (t, p.2))
    (U V : O) (x : P.Generators U V) :
    (withProductParity A B P hAform hBform hAll).degree U V x =
      A.degree U V ((chordEquiv (A.pairData U V) (B.pairData U V) (P.pairData U V)
        hAform hBform (hAll U V)) x).1 +
      B.degree U V ((chordEquiv (A.pairData U V) (B.pairData U V) (P.pairData U V)
        hAform hBform (hAll U V)) x).2 := rfl

local notation "GA" => A.Generators X Y
local notation "GB" => B.Generators X Y
local notation "GP" => P.Generators X Y
local notation "CA" => PolygonClass (TopCat.of M) LA
local notation "CB" => PolygonClass (TopCat.of N) LB
local notation "CP" => PolygonClass (TopCat.of (M × N)) (fun j ↦ Set.prod (LA j) (LB j))
local notation "eG" => chordEquiv (A.pairData X Y) (B.pairData X Y) (P.pairData X Y)
  hAform hBform hH

variable {k : Type} [Field k]

/-- The actual product chord basis identifies product cochains with the tensor of factor
cochains. This map sends a chord to the simple tensor of its projections. -/
@[expose]
def productCochainEquiv : (GP →₀ k) ≃ₗ[k] (GA →₀ k) ⊗[k] (GB →₀ k) :=
  (Finsupp.domLCongr eG).trans (finsuppTensorFinsupp' k GA GB).symm

/-- The cochain equivalence has the required action on actual chord generators. -/
theorem productCochainEquiv_single (x : GP) :
    productCochainEquiv A B P X Y hAform hBform hH (Finsupp.single x (1 : k)) =
      Finsupp.single (eG x).1 1 ⊗ₜ[k] Finsupp.single (eG x).2 1 := by
  apply (finsuppTensorFinsupp' k GA GB).injective
  simp [productCochainEquiv]

/-- The actual chord-to-tensor cochain equivalence preserves each complete parity piece. -/
theorem productCochainEquiv_parity_iff (g : GA → ZMod 2) (h : GB → ZMod 2)
    (p : ZMod 2) (z : GP →₀ k) :
    productCochainEquiv A B P X Y hAform hBform hH z ∈
        ((FloerCountData.freeGrading k g).tensorProduct
          (FloerCountData.freeGrading k h)).piece p ↔
      z ∈ (FloerCountData.freeGrading k
        (chordParity (A.pairData X Y) (B.pairData X Y) (P.pairData X Y)
          hAform hBform hH g h)).piece p := by
  have hp : chordParity (A.pairData X Y) (B.pairData X Y) (P.pairData X Y)
      hAform hBform hH g h = (fun q ↦ g (eG q).1 + h (eG q).2) := by
    funext q
    rfl
  rw [hp]
  rw [← tensorFinsupp_parity_iff g h p]
  simpa only [productCochainEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply] using
      rename_freeGrading_mem_iff eG g h p z

variable [∀ x y, Finite (UnaryRigid A X Y x y)]
  [∀ x y, Finite (UnaryRigid B X Y x y)]
  [∀ x y, Finite (UnaryRigid P X Y x y)]

/-- The actual product unary coefficient, expressed in the proved paired-chord basis. -/
@[expose]
def pairedUnaryCoefficient (w : CP →+ Additive kˣ) (x y : GA × GB) : k :=
  unaryCoefficient P X Y w ((eG).symm x) ((eG).symm y)

/-- Corrected split product differential for the actual geometric unary coefficients.
The equivalence `e` and class compatibility `hc` are the unresolved geometric
correspondence; `hw` states the exact common-end normalization required of the weights. -/
theorem correctedSplitProductDifferential [Fintype GA] [Fintype GB]
    (pa : CP →+ CA) (pb : CP →+ CB)
    (wa : CA →+ Additive kˣ) (wb : CB →+ Additive kˣ) (wp : CP →+ Additive kˣ)
    (hw : ∀ c, wp c = wa (pa c) + wb (pb c))
    (e : ∀ x y : GA × GB,
      UnaryRigid P X Y ((eG).symm x) ((eG).symm y) ≃
        RigidPair (UnaryRigid A X Y) (UnaryRigid B X Y) x y)
    (hc : ∀ (x y : GA × GB) u,
      (pa (unaryClass P X Y ((eG).symm x) ((eG).symm y) u),
        pb (unaryClass P X Y ((eG).symm x) ((eG).symm y) u)) =
      rigidClass (unaryClass A X Y) (unaryClass B X Y) (e x y u)) :
    (countDifferential (pairedUnaryCoefficient A B P X Y hAform hBform hH wp)).comp
        (finsuppTensorFinsupp' k GA GB).toLinearMap =
      (finsuppTensorFinsupp' k GA GB).toLinearMap.comp
        (JainFirst.splitDifferential
          (countDifferential (unaryCoefficient A X Y wa))
          (countDifferential (unaryCoefficient B X Y wb))) := by
  apply differential_tensor_of_coefficients
  intro x y
  change weightedCount (unaryClass P X Y ((eG).symm x) ((eG).symm y))
      (characterValue wp) = _
  have hweight : weightedCount (unaryClass P X Y ((eG).symm x) ((eG).symm y))
        (characterValue wp) =
      weightedCount (fun u ↦
        (pa (unaryClass P X Y ((eG).symm x) ((eG).symm y) u),
          pb (unaryClass P X Y ((eG).symm x) ((eG).symm y) u)))
        (characterValue (productCharacter wa wb)) := by
    unfold weightedCount
    apply Finset.sum_congr rfl
    intro u _
    exact congrArg (fun v : Additive kˣ ↦ (v.toMul : k))
      (hw (unaryClass P X Y ((eG).symm x) ((eG).symm y) u))
  rw [hweight, weightedCount_of_equiv _ (rigidClass (unaryClass A X Y)
    (unaryClass B X Y)) (e x y) (hc x y)]
  exact weightedCount_character (unaryClass A X Y) (unaryClass B X Y) wa wb x y

/-- Choosing the product character by projected class evaluation discharges the weight
normalization premise. The rigid correspondence and projected class identity remain open. -/
theorem correctedSplitProductDifferential_productCharacter [Fintype GA] [Fintype GB]
    (pa : CP →+ CA) (pb : CP →+ CB)
    (wa : CA →+ Additive kˣ) (wb : CB →+ Additive kˣ)
    (e : ∀ x y : GA × GB,
      UnaryRigid P X Y ((eG).symm x) ((eG).symm y) ≃
        RigidPair (UnaryRigid A X Y) (UnaryRigid B X Y) x y)
    (hc : ∀ (x y : GA × GB) u,
      (pa (unaryClass P X Y ((eG).symm x) ((eG).symm y) u),
        pb (unaryClass P X Y ((eG).symm x) ((eG).symm y) u)) =
      rigidClass (unaryClass A X Y) (unaryClass B X Y) (e x y u)) :
    (countDifferential (pairedUnaryCoefficient A B P X Y hAform hBform hH
        (wa.comp pa + wb.comp pb))).comp (finsuppTensorFinsupp' k GA GB).toLinearMap =
      (finsuppTensorFinsupp' k GA GB).toLinearMap.comp
        (JainFirst.splitDifferential
          (countDifferential (unaryCoefficient A X Y wa))
          (countDifferential (unaryCoefficient B X Y wb))) := by
  exact correctedSplitProductDifferential A B P X Y hAform hBform hH pa pb wa wb
    (wa.comp pa + wb.comp pb) (fun _ ↦ rfl) e hc

/-- The corrected comparison on the actual free product cochain module. The canonical
generator equivalence intertwines the actual count differential with the tensor differential. -/
theorem correctedSplitProductDifferential_cochains [Fintype GA] [Fintype GB] [Fintype GP]
    (pa : CP →+ CA) (pb : CP →+ CB)
    (wa : CA →+ Additive kˣ) (wb : CB →+ Additive kˣ) (wp : CP →+ Additive kˣ)
    (hw : ∀ c, wp c = wa (pa c) + wb (pb c))
    (e : ∀ x y : GA × GB,
      UnaryRigid P X Y ((eG).symm x) ((eG).symm y) ≃
        RigidPair (UnaryRigid A X Y) (UnaryRigid B X Y) x y)
    (hc : ∀ (x y : GA × GB) u,
      (pa (unaryClass P X Y ((eG).symm x) ((eG).symm y) u),
        pb (unaryClass P X Y ((eG).symm x) ((eG).symm y) u)) =
      rigidClass (unaryClass A X Y) (unaryClass B X Y) (e x y u)) :
    (productCochainEquiv A B P X Y hAform hBform hH).toLinearMap.comp
        (countDifferential (unaryCoefficient P X Y wp)) =
      (JainFirst.splitDifferential
        (countDifferential (unaryCoefficient A X Y wa))
        (countDifferential (unaryCoefficient B X Y wb))).comp
          (productCochainEquiv A B P X Y hAform hBform hH).toLinearMap := by
  let f : (GP →₀ k) ≃ₗ[k] GA × GB →₀ k := Finsupp.domLCongr eG
  let t := finsuppTensorFinsupp' k GA GB
  apply LinearMap.ext
  intro z
  apply t.injective
  have hn := LinearMap.congr_fun (countDifferential_rename eG
    (unaryCoefficient P X Y wp)) z
  have ht := LinearMap.congr_fun
    (correctedSplitProductDifferential A B P X Y hAform hBform hH
      pa pb wa wb wp hw e hc) (t.symm (f z))
  have hn' : countDifferential (pairedUnaryCoefficient A B P X Y hAform hBform hH wp)
      (f z) = f (countDifferential (unaryCoefficient P X Y wp) z) := hn
  have ht' : countDifferential (pairedUnaryCoefficient A B P X Y hAform hBform hH wp)
      (f z) = t (JainFirst.splitDifferential
        (countDifferential (unaryCoefficient A X Y wa))
        (countDifferential (unaryCoefficient B X Y wb)) (t.symm (f z))) := by
    simpa only [t, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      using ht
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, productCochainEquiv,
    LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, f, t] using hn'.symm.trans ht'

end Product

end JainFirst.Floer.SplitProduct
