#!/usr/bin/env python3
"""Build the exact-application proof revision and recheck active mathematical references.

Run only after the proof-reduction metadata migration. This manuscript change
records actual sphere and both-boundary disc extraction for the original
relative family using existing fixed graph rescaling and removal theorems.
Full tree extraction and energy, class and index identities remain separate.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import unicodedata
import fitz

ROOT = Path(__file__).resolve().parents[3]
D = ROOT / "blueprint/evidence/proof-reduction-3282-bubble"
OUT = D / "paper"
BASE = json.loads((D / "spec.json").read_text())["baseline"]
TEX = ROOT / "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
PDF = TEX.with_suffix(".pdf")
REF = ROOT / "blueprint/math-references.json"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def norm(text):
    return "".join(c for c in unicodedata.normalize("NFKD", text).casefold() if c.isalnum())

def dump(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")

def base_bytes(path):
    return subprocess.check_output(["git", "show", BASE + ":" + path], cwd=ROOT)

def labels(path):
    pattern = r"\\newlabel\{([^{}]+)\}\{\{([^{}]*)\}\{(\d+)\}"
    return {name: {"number": number, "page": int(page)}
            for name, number, page in re.findall(pattern, path.read_text(errors="replace"))
            if not name.endswith("@cref")}

def compile_tex(tex, directory):
    directory.mkdir(parents=True, exist_ok=True)
    command = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error",
               "-file-line-error", "-output-directory=" + str(directory), str(tex)]
    outputs = []
    for attempt in range(3):
        result = subprocess.run(command, cwd=tex.parent, text=True, errors="replace", capture_output=True)
        outputs.append(result.stdout)
        if result.returncode:
            print(result.stdout[-18000:])
            print(result.stderr)
            raise RuntimeError(f"pdflatex failed on pass {attempt + 1}")
    log = (directory / (tex.stem + ".log")).read_text(errors="replace")
    forbidden = ["There were undefined references", "There were undefined citations",
                 "multiply defined", "LaTeX Error:", "Emergency stop"]
    assert not any(token in log for token in forbidden), "Unresolved final TeX errors/references"
    return directory / (tex.stem + ".pdf"), directory / (tex.stem + ".aux"), log

def extract(path):
    with fitz.open(path) as doc:
        pages = [page.get_text() for page in doc]
    normalized, bodies = [norm(p) for p in pages], []
    for number, page in enumerate(pages, 1):
        lines = page.splitlines()
        while lines and norm(lines[0]) in {str(number), "aislop", "graphpuzzlesii2"+str(number)}:
            lines.pop(0)
        bodies.append(norm("\n".join(lines)))
    return pages, normalized, bodies

def matches(needle, normalized, bodies):
    found = [{"page": i, "endPage": i} for i, page in enumerate(normalized, 1) if needle in page]
    if found:
        return found
    return [{"page": i+1, "endPage": i+2} for i in range(len(bodies)-1)
            if needle in bodies[i]+bodies[i+1]]

def choose(found, expected, identifier, label_page=None):
    assert found, f"PDF search did not match: {identifier}"
    # A broad old page range can contain the same short phrase twice. Resolve
    # an equidistant match with the reference's independently compiled TeX
    # label, never with an arbitrary first occurrence.
    def score(match):
        return (abs(match["page"]-expected),
                abs(match["page"]-label_page) if label_page is not None else 0)
    ranked = sorted(found, key=lambda x: (score(x), x["page"]))
    if len(ranked)>1:
        assert score(ranked[0]) != score(ranked[1]), \
            f"Ambiguous PDF phrase location: {identifier}: {found}"
    return ranked[0]

OUT.mkdir(parents=True, exist_ok=True)
source = json.loads(REF.read_text())
baseline = json.loads(base_bytes("blueprint/math-references.json"))
patches = json.loads((D / "paper-reference-patches.json").read_text())
active_ids = {n["id"] for n in json.loads((ROOT / "blueprint/milestones.json").read_text())["nodes"]}
assert set(source["nodes"]) == active_ids
assert set(source["references"]) == set(baseline["references"])
original_tex = base_bytes("paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex")
original_pdf = base_bytes("paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf")
assert sha(original_tex) == baseline["sources"]["manuscript"]["texSha256"]
assert sha(original_pdf) == baseline["sources"]["manuscript"]["sha256"]
old_bib = re.findall(rb"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", original_tex)
new_bib = re.findall(rb"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", TEX.read_bytes())
assert len(old_bib) == len(set(old_bib)) == 26
assert len(new_bib) == len(set(new_bib)) == 27
assert set(new_bib) - set(old_bib) == {b"FZ15"}
assert [key for key in new_bib if key != b"FZ15"] == old_bib
for key, patch in patches.get("references", {}).items():
    assert key in source["references"] and source["references"][key]["source"] == "manuscript"
    assert set(patch) <= {"search", "location", "note", "texLabel"}
    source["references"][key].update(patch)
for key, patch in patches.get("nodes", {}).items():
    assert key in active_ids and set(patch) <= {"context", "note"}
    source["nodes"][key].update(patch)

with tempfile.TemporaryDirectory(prefix="proof-paper-3282-bubble-") as tmpname:
    tmp = Path(tmpname)
    oldtex = tmp / TEX.name
    oldtex.write_bytes(original_tex)
    oldpdf = tmp / "original.pdf"
    oldpdf.write_bytes(original_pdf)
    _, oldaux, oldlog = compile_tex(oldtex, tmp / "old-build")
    newpdf, newaux, newlog = compile_tex(TEX, tmp / "new-build")
    old_labels, new_labels = labels(oldaux), labels(newaux)
    assert old_labels.keys() <= new_labels.keys(), "An existing manuscript label was removed"
    old_pages, old_normal, old_bodies = extract(oldpdf)
    pages, normalized, bodies = extract(newpdf)
    locations = []
    label_range_extensions = []
    for identifier, record in source["references"].items():
        if record["source"] != "manuscript":
            assert record == baseline["references"][identifier]
            continue
        old = baseline["references"][identifier]
        label = record.get("texLabel")
        assert label in new_labels and old.get("texLabel") in old_labels, (identifier, label)
        old_match = choose(matches(norm(old["search"]), old_normal, old_bodies),
                           (old["page"]+old["endPage"])/2, identifier+" (old)",
                           old_labels[old["texLabel"]]["page"])
        assert old["page"] <= old_match["page"] <= old_match["endPage"] <= old["endPage"], identifier
        expected = old_match["page"] + new_labels[label]["page"] - old_labels[old["texLabel"]]["page"]
        found = matches(norm(record["search"]), normalized, bodies)
        match = choose(found, expected, identifier+" (new)", new_labels[label]["page"])
        shift = match["page"]-old_match["page"]
        record["page"] = max(1, old["page"]+shift)
        record["endPage"] = min(len(pages), max(old["endPage"]+shift, match["endPage"]))
        if old["page"] <= old_labels[old["texLabel"]]["page"] <= old["endPage"]:
            # Preserve the originally included statement/equation as well as
            # the search phrase when they move onto different pages.
            previous_range = [record["page"], record["endPage"]]
            record["page"] = min(record["page"], new_labels[label]["page"])
            record["endPage"] = max(record["endPage"], new_labels[label]["page"])
            if [record["page"], record["endPage"]] != previous_range:
                label_range_extensions.append({"id": identifier, "rangeBefore": previous_range,
                    "rangeAfter": [record["page"], record["endPage"]], "label": label,
                    "reason": "Preserve inclusion of the originally included compiled statement/equation label as well as the matched phrase."})
        assert record["page"] <= match["page"] <= match["endPage"] <= record["endPage"]
        locations.append({"id": identifier, "search": record["search"], "texLabel": label,
            "oldLabel": old_labels[old["texLabel"]], "newLabel": new_labels[label],
            "oldMatch": old_match, "newMatches": found, "selectedMatch": match,
            "page": record["page"], "endPage": record["endPage"]})
    assert len(locations) == 88, "Every manuscript reading location must be rechecked"
    shutil.copyfile(newpdf, PDF)
    source["sources"]["manuscript"].update({
        "edition": "Manuscript revised 11 December 2026: actual sphere and disc extraction in the relative family",
        "pages": len(pages), "sha256": sha(PDF.read_bytes()), "texSha256": sha(TEX.read_bytes()),
    })
    for name, src in source["sources"].items():
        if name != "manuscript":
            assert src == baseline["sources"][name]
    assert set(source["nodes"]) == active_ids
    dump(REF, source)
    preview_queries = [('bubble-concentration', 'Bubble extraction in the relative family'),
                       ('physical-nonconstancy', 'would make'),
                       ('finite-physical-area', 'On each fixed source fibre'),
                       ('actual-boundary-bubble', 'In the lower case the label is')]
    preview_reasons = {1: ["title-and-abstract"]}
    for identifier, phrase in preview_queries:
        found = matches(norm(phrase), normalized, bodies)
        assert found, f"Changed manuscript phrase not found: {identifier}"
        for match in found:
            for page in range(match["page"], match["endPage"] + 1):
                preview_reasons.setdefault(page, []).append(identifier)
    previews = []
    with fitz.open(PDF) as doc:
        for page, reasons in sorted(preview_reasons.items()):
            name = f"preview-page-{page:02}.png"
            doc[page-1].get_pixmap(matrix=fitz.Matrix(1.25, 1.25), alpha=False).save(OUT / name)
            previews.append({"path": "blueprint/evidence/proof-reduction-3282-bubble/paper/"+name,
                             "page": page, "reasons": reasons})
        long_spans = []
        for number, page in enumerate(doc, 1):
            for block in page.get_text("dict")["blocks"]:
                for line in block.get("lines", []):
                    for span in line.get("spans", []):
                        x0,y0,x1,y1=span["bbox"]
                        if x0 < -1 or y0 < -1 or x1 > page.rect.width+1 or y1 > page.rect.height+1:
                            long_spans.append({"page": number, "text": span["text"], "bbox": span["bbox"]})
    def overfull(log):
        return [float(x) for x in re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide\)", log)]
    receipt = {
        "schema": 1, "date": "2026-12-11", "baseline": BASE,
        "eventCommit": os.environ.get("GITHUB_SHA"), "runId": os.environ.get("GITHUB_RUN_ID"),
        "exitCode": 0, "engine": "pdflatex", "passesPerEdition": 3,
        "texSha256": sha(TEX.read_bytes()), "pdfSha256": sha(PDF.read_bytes()),
        "oldTexSha256": sha(original_tex), "oldPdfSha256": sha(original_pdf),
        "oldPages": len(old_pages), "pages": len(pages),
        "oldLabelCount": len(old_labels), "newLabelCount": len(new_labels),
        "allOldLabelsPreserved": True,
        "oldBibliographyKeys": [k.decode() for k in old_bib],
        "newBibliographyKeys": [k.decode() for k in new_bib],
        "allOldBibliographyKeysPreservedInOrder": True,
        "addedBibliographyKeys": ["FZ15"],
        "newLabels": sorted(new_labels.keys()-old_labels.keys()),
        "numberingChanges": {key: {"old": old_labels[key]["number"], "new": new_labels[key]["number"]}
                            for key in old_labels if old_labels[key]["number"] != new_labels[key]["number"]},
        "referenceCount": len(source["references"]), "manuscriptSearchCount": len(locations),
        "allManuscriptSearchesMatched": True, "activeBindings": len(active_ids),
        "externalSourcesAndReferencesUnchanged": True,
        "referencePatchSha256": sha((D / "paper-reference-patches.json").read_bytes()),
        "labelRangeExtensions": label_range_extensions,
        "finalReferencesSha256": sha(REF.read_bytes()),
        "baselineOverfullBoxesPt": overfull(oldlog), "revisedOverfullBoxesPt": overfull(newlog),
        "spansOutsidePage": long_spans, "previewPages": previews,
        "scope": "TeX build, citations/labels, all PDF searches and changed-page geometry. The manuscript proves actual interior and both-boundary bubble extraction in the selected varying relative family, preserving the original threshold, rescalings, frozen physical datum and labels. Full tree extraction and energy/class/index conservation remain separate. Earlier peer reductions are preserved. Lean acceptance and mathematical review are separate.",
    }
    dump(OUT / "build-provenance.json", receipt)
    dump(OUT / "reference-reindex-review.json", {"locations": locations, "previewPages": previews})
    dump(OUT / "extracted-pages.json", pages)
    (OUT / "final-build.txt").write_text(newlog)
    dump(OUT / "compiled-labels.json", new_labels)
    print(json.dumps({key: receipt[key] for key in ["exitCode","pages","oldPages","newLabelCount","manuscriptSearchCount","activeBindings","baselineOverfullBoxesPt","revisedOverfullBoxesPt","spansOutsidePage"]}, ensure_ascii=False))
