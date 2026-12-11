# Public evidence and complete expression reconstruction

The public evidence for [run 48451753075, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48451753075) consists of individually reviewed textual mathematics, compiler records and hash-based provenance. The proof source is `8aae6fe5829cafb925b5882268572ce5dbfa2054`; the execution controller is `70c38f7dd2f777c20e6fa2e0d8997a7a6ff9406e`. The final evidence-publication commit is a separate identity recorded by the accepted bindings.

## Direct public files

The [public text manifest](../../../blueprint/evidence/continuation-local-fullness-4f58/public-text-manifest.json) has SHA256:

`f710f5eff1b34cc66792f7606ab3f75b25f72362e66a96b2db8286004084e03a`

It binds **33 direct UTF8 files totalling 9,826,394 bytes**. These are ordinary repository files, not archive parts:

| Location | Contents |
| --- | --- |
| `blueprint/evidence/continuation-local-fullness-4f58/text/evidence/run/` | Original common invocation, plan, strict-result and summary records. |
| `blueprint/evidence/continuation-local-fullness-4f58/text/evidence/direct-ivt/` | The separate fresh direct-IVT invocation, plan and strict-result records. |
| `blueprint/evidence/continuation-local-fullness-4f58/text/evidence/control/` | Original source/input boundary, dependency and native-hydration records, compiler/restoration commands, runtime inventory and source graph. |
| Other files under `blueprint/evidence/continuation-local-fullness-4f58/text/` | The actual audit inventory, producer manifest, integrity/extraction records, reviewed public provider projection and independent checker source. There are 27 files under this prefix. |
| This validation directory | Six expression, tool and review files listed below. Independent mathematical, contract and integration acceptances remain separate records. |

The manifest states which records are verbatim and which provider record is a documented exact field projection. Its preparation-time scope statement is preserved; it is not itself a claim of completed remote publication or mathematical acceptance.

## All actual mathematical expressions are public

The canonical expression package contains **all 34 complete public types and all 16 complete definition bodies**, represented by **655 lossless text aliases**. It also contains all **196 actual-origin axiom records**, including the inventory underlying the private/generated-declaration review. The readable version adds 23 namespace abbreviations and 30 common-prefix aliases. These are reversible display substitutions, with no logical rewriting or information deletion.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| [actual-expression-package.json](actual-expression-package.json) | 648,038 | `58a0a446f89d41be12b5509f2aa1a2c5db5b38b2bd94f13ad4eba0f1ab8055e0` |
| [actual-expression-readable.json](actual-expression-readable.json) | 397,495 | `3b7ea1f51a00a0041463d820a4d3c9fa83c4dbd5928609040100922f14a4441a` |
| [review_actual_audit.js](review_actual_audit.js) | 17,364 | `b3f8dacad96c229e22c0a86c85ef878e85e45bcc6e53bf15e1af64724b2f5765` |
| [verify_actual_expression_package.py](verify_actual_expression_package.py) | 5,170 | `6f5eef1dc0f514d8a097d8553193d2ce00ecca1c67cb76088b2e6b329e0c60e4` |
| [actual-expression-reconstruction.json](actual-expression-reconstruction.json) | 1,605 | `393ce4e6d7ad8aab63eff0625222a621ff82caa163e94bcc50fe59186f68998b` |
| [public-expression-scope-review.json](public-expression-scope-review.json) | 4,397 | `2948f776fb1bdd0f41ada501cd136ccb23a16708b7dacd9a433f8f343a3e5440` |

The complete original audit stream has SHA256 `2214cc8ae1246a69cd14620ac91ca2f6266fe6cf805d3f35cafd15fb826e41e6`. The reconstruction receipt binds these public displays to that actual stream. The public package itself is sufficient to reconstruct every complete expression; access to the private original ZIP or raw audit log is not required.

## Reconstruct the complete expressions using only public files

Run the following from the repository root. It loads the reviewed verifier's parser and alias decoder without invoking its raw-log CLI, verifies both file pins, expands every canonical expression, and checks its original character count, UTF8 byte count and SHA256 from `portableDisplayReceipt.renderings`. It writes the resulting complete expressions as JSON to standard output; redirect that output to a new file if desired.

```python
from collections import Counter
import hashlib
import json
from pathlib import Path
import runpy
import sys

base = Path("docs/validation/continuation-local-fullness-4f58")
helper = base / "verify_actual_expression_package.py"
raw = (base / "actual-expression-package.json").read_bytes()
sha = lambda data: hashlib.sha256(data).hexdigest()

assert sha(helper.read_bytes()) == (
    "6f5eef1dc0f514d8a097d8553193d2ce00ecca1c67cb76088b2e6b329e0c60e4"
)
assert sha(raw) == (
    "58a0a446f89d41be12b5509f2aa1a2c5db5b38b2bd94f13ad4eba0f1ab8055e0"
)

api = runpy.run_path(str(helper))
package = api["loads"](raw.decode("utf-8"))
expand = api["decoder"](package["aliases"], "S")
renderings = package["portableDisplayReceipt"]["renderings"]
originals = {row["name"]: row for row in renderings}
assert len(originals) == len(renderings) == 34

seen = set()
counts = Counter()
output = []
for row in package["expressions"]:
    key = (row["name"], row["field"])
    assert key not in seen
    seen.add(key)
    field = row["field"]
    assert field in ("type", "body")
    text = expand(row["text"])
    encoded = text.encode("utf-8")
    expected = originals[row["name"]]
    assert len(text) == row["full_chars"]
    assert len(encoded) == expected[field + "_bytes"]
    assert sha(encoded) == expected[field + "_sha256"]
    counts[field] += 1
    output.append({
        "name": row["name"],
        "field": field,
        "sha256": sha(encoded),
        "text": text,
    })

assert counts == {"type": 34, "body": 16}
assert len(package["actualOriginAxiomRows"]) == 196
json.dump({
    "sourceCommit": package["sourceCommit"],
    "expressions": output,
}, sys.stdout, ensure_ascii=False, indent=2)
print()
```

This public-only route was exercised for all 50 expressions and matched every original digest and byte count. It executes no Lean expressions and grants no mathematical acceptance.

If an authenticated complete original audit log is separately available, the existing CLI additionally compares both public views and every origin row directly with that raw log:

```bash
python docs/validation/continuation-local-fullness-4f58/verify_actual_expression_package.py \
  /path/to/authenticated/complete-actual-audit.log
```

The CLI first requires the raw log's exact digest. This optional comparison does not imply that the raw log or ZIP is part of the public tree.

## Original ZIP retention and the superseded publication plan

The two original ZIPs are retained privately for the repository owner, in addition to the original authenticated GitHub Actions artifacts. Their public size and hash record is [original-archive-retention.json](original-archive-retention.json), SHA256 `5a2f0eb7605f38c530c9617beb6dd59e106c5d2cf3e9ce6e3febe2771613184b`.

| Original | Bytes | SHA256 |
| --- | ---: | --- |
| Successful proof artifact, run `48451753075`, artifact `16359461645` | 21,676,855 | `132e1dc48ed3a263d513ca090e0f4cc58dff713412197c551e2add778ade4b77` |
| Separate reference artifact, run `48236704589`, artifact `16252209941` | 8,072,617 | `ec7d3227d403e92d77848bc8be1bc8fe63d4663a564ba1c9ccd7362de65529e1` |

Private access identifiers and URLs are absent from the public record. Automatic approval review rejected public disclosure of an opaque raw archive chunk; that payload was not retried through another transport. The old 250-part raw-archive plan is historical and unpublished: no corresponding reconstruction tree or old sealed/part manifest is included in this publication. The local reconstruction experiment for that abandoned layout is not evidence that such a public archive tree exists.

The replacement preserves publicly reconstructible complete mathematics and independently reviewed textual build evidence. Its original-byte, compiler, mathematical, original-contract and final integration claims remain explicitly separated in their respective acceptance records.
