# Independent review of the first ordinary-directional compiler repair

**PASS for the exact source repair and its intended mathematical scope. The repaired sources are uncompiled; no fresh compiler or audit acceptance is claimed.**

## Immutable binding

Reviewed research commit `2153d01b96d637cbca91f002609cd9629f8afb2e`, tree `df734108918737cc770b7d07158553323cd91b16`, directly over proof source `46732eceae402a6364cb09c32ba4ed234785f704`. Its complete comparison contains only the two candidate source copies and their README/repair record.

| Logical owner | Repaired SHA256 | Bytes / LF lines |
| --- | --- | ---: |
| JainFirst.Pairwise.NativeOrdinaryCentredDirectionalConjugacy | `768a74a246168050f9df5b0008aaa165405f7e36c26f955969fcf6e39e3a6074` | 11833 / 218 |
| JainFirst.Pairwise.NativeOrdinaryOriginalDirectional | `aedd4cd1b4a761e4fcba49e86d3f0ca6f315beaf261ad50ec47af545ec12b9c1` | 4253 / 85 |

I read both complete immutable files. Removing exactly one `include hH` command and one `include hw hs hH` command, with their inserted blank lines, reproduces every original byte: respectively SHA256 `199a82de1cc74b92d7908f143ab996e8387057861eb2785fd6b020a8e68b42b3` and `e8fdd9587e75b9cde62253e4a660b82d248ba8ea7417b7a2354739752ee3a83d`. Every other proof, written theorem header, import and option is unchanged.

## Actual diagnosis and contract change

The original run is `48610611141/1`, job `149381655645`, orchestration `9cc0b8fdc336ef2f1fb9dfcfda75a444b07fcf88`, proof source `46732eceae402a6364cb09c32ba4ed234785f704`. I independently read and hashed its original 13529-byte incremental log, SHA256 `c5025752c7cd9be4bb584f3799c2e7bc6cde75fda03dd83bd718b9864400fe6f`.

That log reports unknown `hH` at four uses in CentredDirectionalConjugacy. Its elaborated contexts omit the equality although the source section declares it. The repaired command retains the existing equality between the actual ordinary Hamiltonian and the same height Hamiltonian in all four public theorem telescopes. That equality is used by the genuine finite-coefficient/physical-Hamiltonian bridge; discarding it is not mathematically justified.

The final OriginalDirectional owner had not compiled. Its already declared stage-weight proof `hw`, height-stage proof `hs`, and Hamiltonian equality `hH` occur only in the two proof bodies. Explicitly including them is a bounded static consequence of the observed omission pattern. It is not an additional reproduced diagnostic.

These commands intentionally change the inferred exported types by retaining necessary existing hypotheses. The repair is not described as theorem-type-preserving or merely proof-local. The existing caller argument order already supplies these hypotheses. No desired inverse, Fredholmness certificate, or tail certificate for the already selected original chart is introduced as a new premise.

## Mathematical scope and remaining gate

The same original sections, solutions, weights, frames and radii remain in every construction. The completed source and target equivalences are still obtained before quantifying over directional slopes. Actual coefficient covariance, scalar correction, completed conjugacy, Fredholm transport and the use of original weighted surjectivity are unchanged.

The actual failed run supersedes the earlier source-only expectation that this telescope would elaborate. It does not establish that all later diagnostics were merely cascading, and this review does not infer successful elaboration from the source delta. The next exact-source run must compile all five roots freshly and print the full restored public types in the exhaustive actual-origin audit. The original run produced no fresh audit. The broader continuation action remains Open.
