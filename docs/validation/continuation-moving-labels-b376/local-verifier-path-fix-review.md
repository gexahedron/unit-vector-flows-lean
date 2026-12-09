# Independent review of local verifier directory-alias correction

Reviewed on 2026-12-09 for
`capped-weights--continuation-moving-track-labels`.

**Source-review verdict: passed for the exact verifier correction.** This note
does not accept a compiler run, an audit transcript, or the mathematical action.

The reviewed control is
`tools/lean/verify_continuation_moving_labels_b376.py`.

| Version | SHA256 |
| --- | --- |
| Previously reviewed archived verifier | `2d27c8fb3cea3e77bcc2389bd84a0077d7e11e148d79e3afa6695db242642cb9` |
| Corrected verifier | `5b2c88ec217bf119832ce6687a5d2b35a00bff65f175e54409d25c1e748dee2d` |

## Concrete issue

The main verifier canonicalizes its selected run directory. The genuine common
checker records borrowed targets through a logical build-directory alias. A
lexical `Path(target).relative_to(run / "strict")` therefore rejects valid
targets whose directory alias and physical directory denote the same location.

The complete old and new verifier sources were compared. The only change is:

```python
target_path = Path(target)
relative = (target_path.parent.resolve() / target_path.name).relative_to(
    (run / "strict").resolve())
```

This canonicalizes the target's directory parent and the selected strict-run
directory, while retaining the target's exact final basename. It does not
resolve an artifact leaf through a symlink into an inherited cache object.

## Preserved checks and verification

The exact-run containment operation remains mandatory. The subsequent owned
basename exclusion and borrowed-source SHA256 check are unchanged. All source,
compiler, configuration, harness, plan, input-stability, output, log,
public-type, definition-body and recursive-axiom gates are unchanged. No running
compiler or common-checker source was edited by this verifier correction.

An independent read-only path probe covered all 8892 borrowed target entries in
the earlier preserved common run. The original lexical operation rejected all
8892 solely because of the directory alias. The corrected operation produced
exactly the same relative names as the original logical strict directory for
every entry, with zero mismatches. This probe inspected metadata and directory
identity; it did not accept or rerun the earlier failed compiler attempt.

Execution of this exact corrected verifier is appropriate after the selected
current common run has completed and its records are stable. A passed executable
result must still receive independent artifact, full type/body, original-contract
and final-diff review before the action status changes.
