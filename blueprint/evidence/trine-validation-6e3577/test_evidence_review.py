"""Synthetic parser/integrity tests; these provide no Lean execution evidence."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
import zipfile

from review_trine_evidence import ALLOWED, Evidence, PARTS, PROFILES, Rejected, audit_review, file_sha, normalized_imports, owned_dependency, sha


def transcript(profile_name):
    p = PROFILES[profile_name]
    package = p["package"]
    entries = []
    for name, (origin, kind) in p["public"].items():
        entries.append({"name": package + "." + name, "module": package + "." + origin,
                        "kind": kind, "private": False, "exported": True,
                        "required_public": True, "type_fingerprint": 123,
                        "axioms": sorted(ALLOWED)})
    # Include a private generated declaration to exercise origin completeness.
    entries.append(dict(entries[0], name="_private.synthetic.generated", private=True,
                        exported=False, required_public=False))
    axiom_fields = {"name", "module", "kind", "private", "required_public", "axioms"}
    if profile_name == "compactness-selection":
        axiom_fields.update({"exported", "type_fingerprint"})
    rows = [("AXIOMS", {key: value for key, value in r.items() if key in axiom_fields}) for r in entries]
    if profile_name == "compactness-selection":
        rows += [("PUBLIC", dict({key: r[key] for key in ("name", "module", "kind", "type_fingerprint")},
                                 type="SyntheticTestType", level_parameters=[]))
                 for r in entries if r["required_public"]]
    for origin in sorted({r["module"] for r in entries}):
        actual = [r for r in entries if r["module"] == origin]
        counts = {"module": origin, "declarations": len(actual),
                  "private": sum(r["private"] for r in actual),
                  "required_public": sum(r["required_public"] for r in actual)}
        if profile_name == "compactness-selection":
            counts.update(exported=sum(r["exported"] for r in actual), distinct_axioms=sorted(ALLOWED))
            for kind, plural in (("theorem", "theorems"), ("definition", "definitions"), ("inductive", "inductives")):
                counts["required_" + plural] = sum(r["required_public"] and r["kind"] == kind for r in actual)
        rows.append(("ORIGIN", counts))
    summary = {"declarations": len(entries), "private": 1,
               "required_public": len(p["public"]), "distinct_axioms": sorted(ALLOWED)}
    if profile_name == "compactness-selection":
        summary.update(modules=3, exported=17, allowed_axioms=sorted(ALLOWED),
                       required_theorems=12, required_definitions=4, required_inductives=1)
    else:
        summary["origins"] = 2
    rows.append((p["summary"], summary))
    return rows


def render(rows, profile_name):
    p = PROFILES[profile_name]
    return "\n".join("synthetic:1:0: info: " + p["marker"] + "_" + kind + " " + json.dumps(row)
                     for kind, row in rows).encode()


class AuditTests(unittest.TestCase):
    def test_complete_equation_and_selection_census(self):
        for name in PROFILES:
            self.assertEqual(audit_review(render(transcript(name), name), PROFILES[name])["required_public"], len(PROFILES[name]["public"]))

    def test_foreign_axiom_rejected_even_in_private_generated_declaration(self):
        rows = transcript("compactness-selection")
        next(row for kind, row in rows if kind == "AXIOMS" and row["private"])["axioms"].append("sorryAx")
        with self.assertRaisesRegex(Rejected, "Nonstandard recursive axiom"):
            audit_review(render(rows, "compactness-selection"), PROFILES["compactness-selection"])

    def test_required_theorem_cannot_disappear(self):
        rows = transcript("equation-passage")[1:]
        with self.assertRaisesRegex(Rejected, "Public theorem/definition/inductive census"):
            audit_review(render(rows, "equation-passage"), PROFILES["equation-passage"])

    def test_duplicate_origin_declaration_rejected(self):
        rows = transcript("equation-passage")
        rows.append(copy.deepcopy(rows[0]))
        with self.assertRaisesRegex(Rejected, "Duplicate or absent actual-origin"):
            audit_review(render(rows, "equation-passage"), PROFILES["equation-passage"])

    def test_public_type_fingerprint_must_match_census(self):
        rows = transcript("compactness-selection")
        next(row for kind, row in rows if kind == "PUBLIC")["type_fingerprint"] = 999
        with self.assertRaisesRegex(Rejected, "Public type identity mismatch"):
            audit_review(render(rows, "compactness-selection"), PROFILES["compactness-selection"])

    def test_selection_cannot_downgrade_to_equation_schema(self):
        rows = [(kind, row) for kind, row in transcript("compactness-selection") if kind != "PUBLIC"]
        next(row for kind, row in rows if kind == "TOTAL").pop("allowed_axioms")
        with self.assertRaisesRegex(Rejected, "Wrong fixed TOTAL audit schema"):
            audit_review(render(rows, "compactness-selection"), PROFILES["compactness-selection"])

    def test_selection_requires_public_type_census(self):
        rows = [(kind, row) for kind, row in transcript("compactness-selection") if kind != "PUBLIC"]
        with self.assertRaisesRegex(Rejected, "Elaborated public declaration inventory differs"):
            audit_review(render(rows, "compactness-selection"), PROFILES["compactness-selection"])

    def test_every_fixed_schema_field_is_mandatory(self):
        for profile in PROFILES:
            originals = transcript(profile)
            for index, (kind, row) in enumerate(originals):
                for key in row:
                    modified = copy.deepcopy(originals)
                    modified[index][1].pop(key)
                    with self.subTest(profile=profile, kind=kind, field=key):
                        with self.assertRaisesRegex(Rejected, "Wrong fixed .* audit schema"):
                            audit_review(render(modified, profile), PROFILES[profile])


class ArchiveTests(unittest.TestCase):
    def make(self, root, mutate=None):
        data = b"synthetic-no-proof"
        inventory = {"source_commit": "0" * 40, "files": {"example.txt": {"sha256": sha(data), "bytes": len(data)}}}
        files = {"example.txt": data, "inventory.json": json.dumps(inventory).encode()}
        if mutate:
            mutate(files)
        path = root / "synthetic.zip"
        with zipfile.ZipFile(path, "w") as z:
            for name, content in files.items():
                z.writestr(name, content)
        return path

    def test_external_digest_and_complete_inventory(self):
        with tempfile.TemporaryDirectory() as d:
            path = self.make(Path(d))
            e = Evidence(path, file_sha(path))
            self.assertEqual(e.read("example.txt"), b"synthetic-no-proof")
            with self.assertRaisesRegex(Rejected, "external authenticated SHA256"):
                Evidence(path, "0" * 64)

    def test_member_bytes_must_match_internal_receipt(self):
        with tempfile.TemporaryDirectory() as d:
            path = self.make(Path(d), lambda f: f.update({"example.txt": b"wrong-same-length!"}))
            with self.assertRaisesRegex(Rejected, "Wrong (hash|size)"):
                Evidence(path, file_sha(path))

    def test_unlisted_member_rejected(self):
        with tempfile.TemporaryDirectory() as d:
            path = self.make(Path(d), lambda f: f.update({"unlisted.txt": b"bad"}))
            with self.assertRaisesRegex(Rejected, "inventory is incomplete or excessive"):
                Evidence(path, file_sha(path))

    def test_traversal_rejected_without_extracting(self):
        with tempfile.TemporaryDirectory() as d:
            path = self.make(Path(d), lambda f: f.update({"../escape": b"bad"}))
            with self.assertRaisesRegex(Rejected, "Unsafe member name"):
                Evidence(path, file_sha(path))


class OwnedDependencyTests(unittest.TestCase):
    def setUp(self):
        self.module = "JainFirst.Synthetic.Owned"
        self.stem = self.module.replace(".", "/")
        self.prefix = "/checkout/.lean-ci/runs/123/strict/"
        self.digest = sha(b"synthetic-no-proof")
        self.outputs = {self.prefix + self.stem + suffix: self.digest for suffix in PARTS}

    def check(self, path, preceding=None, digest=None):
        return owned_dependency(path, digest or self.digest, [self.module], self.prefix,
                                self.outputs, {self.module} if preceding is None else preceding)

    def test_all_six_actual_owned_parts_must_be_fresh(self):
        for suffix in PARTS:
            self.assertEqual(self.check(self.prefix + self.stem + suffix), self.module)

    def test_byte_identical_cached_owned_part_is_rejected_for_each_suffix(self):
        for suffix in PARTS:
            with self.assertRaisesRegex(Rejected, "Owned import was stale"):
                self.check("/checkout/.lake/build/lib/lean/" + self.stem + suffix)

    def test_owned_producer_must_precede_consumer(self):
        with self.assertRaisesRegex(Rejected, "Owned import was stale"):
            self.check(self.prefix + self.stem + ".olean", preceding=set())

    def test_owned_bytes_must_match_producer_receipt(self):
        with self.assertRaisesRegex(Rejected, "Owned import was stale"):
            self.check(self.prefix + self.stem + ".ir.sig", digest="0" * 64)


class CompilerPathTests(unittest.TestCase):
    def test_relative_and_absolute_receipts_normalize_to_same_import(self):
        digest = sha(b"synthetic-no-proof")
        raw = {".lake/packages/test/../test/Dependency.olean": digest,
               "/checkout/.lake/packages/test/Dependency.olean": digest}
        self.assertEqual(normalized_imports(raw, "/checkout/"),
                         {"/checkout/.lake/packages/test/Dependency.olean": digest})

    def test_aliases_cannot_claim_different_file_hashes(self):
        raw = {"Dependency.olean": "0" * 64, "/checkout/Dependency.olean": "1" * 64}
        with self.assertRaisesRegex(Rejected, "Compiler aliases have different hashes"):
            normalized_imports(raw, "/checkout/")

    def test_relative_stale_owned_path_still_rejected(self):
        module = "JainFirst.Synthetic.Owned"
        digest = sha(b"synthetic-no-proof")
        normalized = normalized_imports({".lake/build/lib/lean/JainFirst/Synthetic/Owned.olean.private": digest}, "/checkout/")
        for name, value in normalized.items():
            with self.assertRaisesRegex(Rejected, "Owned import was stale"):
                owned_dependency(name, value, [module], "/checkout/.lean-ci/runs/123/strict/", {}, {module})


if __name__ == "__main__":
    unittest.main()
