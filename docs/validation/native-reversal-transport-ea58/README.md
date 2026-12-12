# Reversal preserves the two opposite crossing products

[Source 1bf0c7936](https://github.com/gexahedron/unit-vector-flows-lean/commit/1bf0c793696554c398e888f8db4293811f498929) in [PR #331](https://github.com/gexahedron/unit-vector-flows-lean/pull/331) treats `vertex-zero--reversed-product`. Compare the [statement at dd9ce1b2f](https://github.com/gexahedron/unit-vector-flows-lean/blob/dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e/blueprint/index.html#vertex-zero--reversed-product), the [manuscript](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L4307-L4321) and the [implementation](../../../JainFirst/Pairwise/NativeHeightReversedProduct.lean).

## Which entries are compared

The manuscript writes the columns of the operator in the order of the input chords. In `nativeHeightFourChord` the first Boolean chooses the circle and the second chooses its endpoint. The audit substitutes the literal symmetric member `F.data a`, its height equation `F.height a` and its own anti-equivariance `F.antipode a`. At second bit false, row (true,false) and column (false,false) give the entry called s₂. The reverse entry is s₄. At second bit true the two entries are s₁ and s₃. All four sums use the original units and the same finite instances on the entire isolated quotients.

## Why reversal gives equality

For q from x to y and r from y to x, the signed boundary of the sum of their polygon classes is zero. The proof descends the boundary formula through the native translation quotient. The antipodal reversal sends the two classes to their negatives under the same labelled class map. On their sum the original character agrees with this operation. Multiplicativity therefore identifies the products term by term, without any individual weight invariance assumption.

The two homeomorphisms reverse the arrows. Reindexing the two finite sums in the opposite order and applying the preceding equality proves `nativeHeightReversal_pair_count`. This calculation includes the case of either fibre being empty. The prescribed chord reversal changes precisely the second bit. Substitution gives `nativeHeightFiniteMatrix_reversed_product` over an arbitrary field. No Laurent specialization, factor swap, characteristic-two cancellation or already known vanishing enters the proof.

The supporting revision replaced the earlier unit-proportionality task. The [earlier source](https://github.com/gexahedron/unit-vector-flows-lean/commit/4ef32ecd42536ebf8233cf46df4267e1c5c3ed87) and its [Linux checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48901667649/artifacts/16596756953) concern that superseded statement. The evidence below checks the product itself.

## Verification

Native run `1797049850168874000` checked both owned roots in a fresh namespace with warnings as errors. The [audit](../../../JainFirst/Pairwise/NativeHeightReversedProductAudit.lean) imports the fresh implementation. Its [transcript](audit.txt) covers all 7 declarations, including 4 private ones. The recursive axiom union is `propext`, `Classical.choice` and `Quot.sound`. A separate check compared the sources with the Git commit, verified the manifest, toolchain, input, log and output hashes and checked the origin of the required public heads and of each audited declaration. The [receipt](checked.json) records the digests.

[Linux run 48904965775, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48904965775/attempts/1) passed. The two owned source hashes and the entire fresh audit transcript agree with the native run. Its [Linux checkpoint](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48904965775/artifacts/16597535909) records the dependency progress. Neither platform has a failing owned root.

Reproduce at the source commit with the [shared build procedure](../../build-cache.md).

```sh
python3 tools/lean/local_ci.py plan --base dd9ce1b2fbde08af9d610b5a0cb3b3110fef1c7e \
  --contribution ci/lean/contributions/native-reversal-transport-ea58.json
python3 tools/lean/local_ci.py build --plan .lean-ci/plan.json --jobs 5 --memory-mib 3000 --fresh
```
