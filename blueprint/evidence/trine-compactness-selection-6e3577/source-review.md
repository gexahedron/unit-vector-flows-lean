# Independent source and original-contract review

Reviewer: `/root/gap_selection`, separate from the implementation author.
Action: `ordinary-low-dimensional-compactification--trine-compactness-selection`.
Repository source baseline: `e4cfc4eccfd9864045137615463a9e8683d8e4fe`.

## Decision

Source-level mathematical and original-contract review: **PASS** for the exact
files below. Compiler elaboration, exhaustive audit execution and artifact
acceptance are separate pending gates. This report does not declare the action
Formalized.

| File in `JainFirst/Unconditional/NativeTrineCompactnessSelection/` | SHA-256 |
| --- | --- |
| `Caps.lean` | `c8f0db293a44441f36680d778311db1231fb88168c854a2b1b53a3c2b3ce3c87` |
| `Selection.lean` | `d6b96c4e5ae5b708ecd4e90c38ebc1093f98137f25c8fb99b0c3ac9a175854aa` |
| `Consumers.lean` | `192ba5d83632bb8d046f41163acfd9f9ee42f7c57111bc7994027b5ea045c5a4` |
| `Audit.lean` | `f86d98ea49797df6e78b5356dc0aaa1c2db776ddc0a7a6d98acf4cc5d43e6fc9` |

## Original contract

The original blueprint action asks for one initial ordinary packet selection
whose positive exponential weight is below the datum-independent caps of the
local selected index-two chain theorem, critical concentration-alternative
theorem and relative-chain energy-index theorem. It must preserve every
original ordinary-weight and shared-base-product conclusion on the same
selected output. It does not claim that a previously fixed arbitrary packet
automatically satisfies extra caps, and it does not permit a downstream
consumer to shrink its retained weight or rerun the selector.

## Findings

1. `selectedChainCap`, `concentrationCap` and `relativeChainCap` each choose a
   witness of their published existential theorem using only the already fixed
   height `epsilon` and its positivity and upper-bound proofs. These choices
   precede every local datum, Hilbert parameter, packet and strip sequence.
   Positivity and all three component inequalities of `compactnessCap` are
   proved directly.

2. `exists_retainedSelection` gets the existing selector from
   `selectedWeightOrder_with_originalPacket_retainedIndex` and calls that
   selector exactly once, with
   `min beta (min (compactnessCap epsilon ...) baseRate)`. The base end-jet rate
   is also chosen before the packet, by the published
   `exists_baseStage_ambientQuotientEndJetsCap`. There is no later call of a
   datum or weight selector and no operation replacing the selected weight.

3. Comparing `RetainedSelection` field by field against
   `selectedWeightOrder_with_originalPacket_retainedIndex` confirms retention
   of its rate, positive weight, height and external inequalities, exact family
   and parameter, original packet, local index system, relative-chain law,
   base-model weight bound, every stage weight, base nondegeneracy and native
   admissibility, realized onto base charts, exact gap/regularity/off-centre
   witnesses, and equality of the limiting base index with the derivative
   index of the product named by those witnesses.

4. Comparing against
   `selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices`
   confirms that the ambient base rate and all base end jets are preserved.
   The positive relative cap is available as `relativeChainCap`, and the same
   datum's relative-chain law is retained. `RetainedSelection.base_relative`
   invokes `registerInitialBaseProductChoiceRelativeEvidence` with the record's
   own `acceptance`, `offCenter`, `packet` and `relative` fields. Its target
   explicitly uses that literal `retainedBaseProductChoice`; no new chart
   witness is substituted.

5. The three compactness consumers are literal applications of the chosen cap
   theorems to `K.family.data K.parameter`, `K.family.height K.parameter`,
   `K.family.roundEnds K.parameter`, `K.weight` and `K.offCenter` where required.
   The selected-chain source index, ordered profiles and concentration-free
   hypotheses match the published theorem. The concentration alternative
   requires the actual source index and obtains energy constancy and source
   nonstationarity as conclusions. The relative-chain consumer retains the
   original full relative energy-index law.

6. The implementation correctly limits the selected-chain conclusion to what
   the published theorem exposes: level count, original subsequence and cost.
   It does not assert unproved equality of returned centres or profiles, and
   it does not claim the separate native trine index-two breaking action.

7. `Audit.lean` requires three exact implementation origins and seventeen
   manually named public heads: four definitions, twelve theorems and one
   inductive structure. These match the source declarations. Every declaration
   from the origins is enumerated independently of the required-head list,
   including generated projections, recursors, private declarations and local
   instances. Origin, export visibility, declaration kind and closed elaborated
   types are checked for the required heads, and every originating declaration
   is recursively audited against the standard three axioms. The audit has not
   yet been executed by this reviewer.

## Manuscript correspondence

The manuscript's local family construction chooses a common positive
exponential weight before the generic member and holds it fixed for the
family. Taking an additional finite minimum of datum-independent positive
caps at that initial choice is consistent with that construction and with the
later use of a sufficiently small positive weight. No manuscript correction
is needed for this narrowly defined selection action. This review does not
accept the manuscript's full compactification or gluing conclusions.

## Remaining verification

Run the four exact source modules with strict warning-as-error compilation,
execute the originating-declaration audit, verify compiler and artifact
receipts, and independently compare the compiled exported theorem statements
with the above source contract before changing the blueprint status.
