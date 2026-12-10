# Independent review: plateau coefficients and eight-origin audit

**Verdict: PASS for the stated mathematical implications and source-level audit
coverage.** The reviewer ran no Lean compiler and changed no mathematical source,
pinned driver, or producer receipt. Fresh execution remains required.

## Exact reviewed source

The review concerns working-tree additions over HEAD `fd959950c0c2792521d26bdc50cd6bf5f8dd54b2`, before the
new module and extended audit were committed. Exact file hashes, rather than
that base HEAD alone, identify the reviewed additions:

| File | SHA-256 |
| --- | --- |
| `PlateauCoefficients.lean` | `6dba7a643c52032588b8afa23d65c5193c00ea6f66cc2e12d96a377dd73c3a24` |
| `PhaseAuditScan.lean` | `5cc761db4e4a55cddaa8b9bd486ce6b5cb5babdb3f208fa9ec2c946fe31c925f` |
| Contribution manifest | `77b1bacb76d8e768602a5b93ebe528615ce5a2a05e3a0a4d48bdfe927fe33971` |

## Same-tube coefficient and derivative identities

`continuation_coefficients_eq_pair_of_exact` compares the actual existing
continuation and endpoint-pair principal and zeroth coefficients in the same
supplied `SpatialStripTube T`. The exact-data premise quantifies over every
transverse time and target point. At fixed source `z = (s,t)`, it therefore
identifies both complex-structure endomorphisms at `T.tube (z,x)` and the entire
Hamiltonian functions `y ↦ K.hamiltonian (z,y)` and `y ↦ P.hamiltonian (t,y)`.
The latter function identity also identifies their actual Hamiltonian vector
fields; pointwise equality only at the tube image would not suffice.

The tube, its spatial derivatives, its frame and inverse frame, its radius,
weight, and trace planes are unchanged. Inside the original radius ball the
proof rewrites only the datum-dependent terms in the existing coefficient
formulas. Outside that ball both existing definitions have the same zero
branch. The result is consequently equality of the whole coefficient functions
in the displacement variable, including the radius boundary.

`continuation_fibreDerivatives_eq_pair_of_exact` applies `fderiv` to these
literal function equalities. It introduces no surrogate derivative or
smoothness premise. As usual, equality of Lean's total `fderiv` values is not
itself an assertion of differentiability at every arbitrary displacement.

`continuation_firstJet_eq_pair_of_exact_neighborhood` strengthens the source
hypothesis to a genuine neighborhood `S ∈ 𝓝 z.1`. Continuity of
`(z',x') ↦ z'.1` lifts this to eventual equality of the full principal functions
on a neighborhood of `(z,x)` in `Point × E`. The standard locality theorem
`Filter.EventuallyEq.fderiv_eq` therefore identifies their actual joint
Fréchet derivatives. The fixed-source zeroth function equality identifies its
fibre derivative. The resulting equality retains the entire original formula

\[
 j_s + G(z,x)j_t + DG(z,x)(0,j_0)\,tx + D(F(z,\cdot))(x)j_0.
\]

In particular, the principal-coefficient derivative, including the contribution
from the complex structure and frame, is retained. The proof compares the same
formula at arbitrary `x`, `tx`, and `j`; it does not silently specialize the
background to zero or discard the transverse-state term.

## Signed exterior applications and the boundary margin

The two signed coefficient theorems apply the already proved exterior exact-data
statements from the same retained all-neck preglue certificate. No new exact
collar, component tube, or replacement preglue is selected.

The two signed first-jet theorems correctly use the *wider* retained half-collar,
not merely membership in the closed exterior being evaluated. Writing `s = z.1`,
for `R ≥ start` the negative hypotheses give

\[
 (-start/2+1)-s \ge (R-start)/2+2 \ge 2,
\]

and the positive hypotheses give

\[
 s-(start/2-1) \ge (R-start)/2+2 \ge 2.
\]

Thus even the closed exterior boundary lies strictly inside the appropriate
half-collar. An open ray contained in that half-collar supplies the required
neighborhood. The literal stored threshold suffices; there is no hidden
threshold enlargement. The signs agree with the negative and positive retained
certificates.

These results identify endpoint coefficients in the *same supplied tube*.
They do not identify that tube with an independently chosen translated component
tube, prove a weighted operator conjugacy, or establish a small equation defect
for the patched translation column. No mismatch with the original coefficient
definitions or retained certificate was found. This step indicates no manuscript
correction; the later geometric/operator identifications remain separate work.

## Eight-origin audit extension

The manifest and audit owner arrays agree on exactly eight implementation
modules. Each has direct `public import` and `import all` coverage. An independent
source inventory matches every required `(name, actual owner, kind)` entry:

| Module | Public theorems | Public definitions |
| --- | ---: | ---: |
| PhaseBound | 4 | 0 |
| PhaseAttachment | 7 | 0 |
| PhaseColumn | 5 | 2 |
| PhaseColumnResponse | 9 | 1 |
| PhaseFinite | 1 | 0 |
| PlateauData | 4 | 0 |
| PhaseColumnOperator | 5 | 1 |
| PlateauCoefficients | 7 | 0 |
| **Total** | **42** | **4** |

All previous 39 heads are retained; the new seven are exactly the three generic
comparison theorems and four signed applications reviewed above. There are no
duplicate or missing required names. `PhaseBound` retains its different public
namespace with its correct actual implementation owner.

The four body-print targets still equal the full public-definition inventory:
`physicalDirectionalSource`, `physicalPatchedColumn`, `phaseColumnDensity`, and
`physicalPatchedColumnMap`. The new file adds no public definition. Its local
instance and any generated declarations remain covered by the exhaustive
actual-origin scan, alongside the private arithmetic helpers in `PlateauData`.

Every byte of the audit from `contractDefinitions` onward is identical to the
seven-origin source at `411d77e4e588c3de728c13b7921048df932c13d9`. The checker
suffix beginning `for contractName in contractDefinitions do` has unchanged
SHA-256 `d57c8bace96f5f23177e8bd948f034bbc26c4cbdfaf630c61c9aefd783c11c28`.
Changes are confined to imports, owner inventory, seven required rows, and the
8/46 guard. Actual-origin, export, kind, duplicate, closed-expression,
unsafe/partial, new-axiom, recursive standard-axiom, complete-type, and
complete-body checks were not weakened.

The eventual complete transcript must reconcile 46 public-type rows, four
contract-body rows, eight origin summaries, all private/generated declaration
rows, and one final total. This source review is not that executed transcript.
The full native sliced-inverse action remains Open.

## Inspected dependency identities

| Source | SHA-256 |
| --- | --- |
| PlateauData.lean | `bc60a7824a8a13d16acca6243d7a333a585ae985a1e2f1c00c059ba73890e9b9` |
| HamiltonianImageContinuationWeightedChain.lean | `6f58e41c850f25cca87c1a2728677019f9015126aeb0b75ccedeb8e7e598d7df` |
| SpatialStripFirstChainRule.lean | `7551d4b64815ee2969835218a968936ee01463b489ec5f2eb5c577aeda375f4b` |
| SpatialCoefficientFirstJet.lean | `523ca7ad1e3bc2842ddc2a6e7170288939c31e7643d544df34b87d1ab0a0cc78` |
| HamiltonianImageContinuationEndWindows.lean | `5bd37799159e2fd1c25d5e50315116614699da3f10fa329e5d4d588984b967b9` |
| Pinned mathlib FDeriv/Congr.lean | `58d3642c5435a1458aaec91c7a8883e60636bb20c2c6f6fd1928eda8852bf5f6` |
