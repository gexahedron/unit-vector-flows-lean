#!/usr/bin/env python3
"""Read-only final paper reindex: reuse 6309 helpers, never compile or write repo.

Run with the local PDF-tool Python environment (pypdf/pdfplumber).
Only --out is written. Baseline labels are pinned by 6309 build-provenance,
and baseline TeX/PDF bytes are fetched from the explicit Git base, not rebuilt.
"""
import argparse
import ast
import copy
import hashlib
import json
from pathlib import Path
import re
import subprocess
import unicodedata
import pdfplumber
from pypdf import PdfReader

def write(path, obj):
    path.write_text(json.dumps(obj, ensure_ascii=False, indent=2) + "\n")

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True, type=Path)
    ap.add_argument("--base", default="0c258c123bd967353161a9765d81e59d5897c792")
    ap.add_argument("--build", required=True, type=Path)
    ap.add_argument("--out", required=True, type=Path)
    args = ap.parse_args()
    root, out = args.repo.resolve(), args.out.resolve()
    assert not out.is_relative_to(root), "Review may write only outside the repository"
    out.mkdir(parents=True, exist_ok=True)
    tex_rel = "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
    tex, pdf_rel = root / tex_rel, tex_rel[:-4] + ".pdf"
    stem = tex.stem
    newpdf = args.build / (stem + ".pdf")
    aux = args.build / (stem + ".aux")
    logpath = args.build / (stem + ".log")
    for path in (newpdf, aux, logpath):
        assert path.is_file(), f"Await final build file: {path}"

    helper = root / "blueprint/evidence/proof-reduction-6309/build_paper.py"
    tree = ast.parse(helper.read_text())
    wanted = {"sha", "norm", "labels", "matches", "choose"}
    definitions = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in wanted]
    assert {n.name for n in definitions} == wanted
    env = {"hashlib": hashlib, "unicodedata": unicodedata, "re": re}
    exec(compile(ast.Module(body=definitions, type_ignores=[]), str(helper), "exec"), env)
    norm, labels, matches, choose = [env[n] for n in ["norm", "labels", "matches", "choose"]]
    def extract(path):
        # Same normalization/header handling as6309, with available pypdf in
        # place of unavailable PyMuPDF. Both old and new PDFs use this reader.
        pages = [page.extract_text() for page in PdfReader(path).pages]
        normalized, bodies = [norm(p) for p in pages], []
        for number, page in enumerate(pages, 1):
            lines = page.splitlines()
            while lines and norm(lines[0]) in {str(number), "aislop", "graphpuzzlesii2"+str(number)}:
                lines.pop(0)
            bodies.append(norm("\n".join(lines)))
        return pages, normalized, bodies
    def base_bytes(path):
        return subprocess.check_output(["git", "show", args.base + ":" + path], cwd=root)

    base = subprocess.check_output(["git", "rev-parse", args.base], cwd=root, text=True).strip()
    baseline = json.loads(base_bytes("blueprint/math-references.json"))
    current = json.loads((root / "blueprint/math-references.json").read_text())
    active_ids = {n["id"] for n in json.loads((root / "blueprint/milestones.json").read_text())["nodes"]}
    assert set(current["nodes"]) == active_ids, "Current reference bindings differ from active graph"
    original_tex, original_pdf = base_bytes(tex_rel), base_bytes(pdf_rel)
    source = baseline["sources"]["manuscript"]
    assert digest(original_tex) == source["texSha256"]
    assert digest(original_pdf) == source["sha256"]
    provenance = json.loads(base_bytes("blueprint/evidence/proof-reduction-3282-bubble/paper/build-provenance.json"))
    assert provenance["texSha256"] == digest(original_tex)
    assert provenance["pdfSha256"] == digest(original_pdf)
    oldlabels = json.loads(base_bytes("blueprint/evidence/proof-reduction-3282-bubble/paper/compiled-labels.json"))
    assert len(oldlabels) == provenance["newLabelCount"]
    newlabels = labels(aux)
    assert oldlabels.keys() <= newlabels.keys(), "Existing compiled label removed"
    numbering = {k: {"old": oldlabels[k]["number"], "new": newlabels[k]["number"]}
                 for k in oldlabels if oldlabels[k]["number"] != newlabels[k]["number"]}
    assert not numbering, numbering
    bib = lambda raw: re.findall(rb"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", raw)
    assert bib(original_tex) == bib(tex.read_bytes()), "Bibliography keys changed"
    old_margin = original_tex.split(b"% Full references appear in the margin", 1)[1].split(b"\\begin{document}", 1)[0]
    new_margin = tex.read_bytes().split(b"% Full references appear in the margin", 1)[1].split(b"\\begin{document}", 1)[0]
    assert old_margin == new_margin, "Established citation/margin preamble changed"
    assert current["references"].keys() == baseline["references"].keys()
    for k, v in baseline["sources"].items():
        if k != "manuscript":
            assert current["sources"][k] == v, k
    for k, v in baseline["references"].items():
        if v["source"] != "manuscript":
            assert current["references"][k] == v, k

    baseline_pdf_path = out / ("baseline-" + args.base[:8] + ".pdf")
    baseline_pdf_path.write_bytes(original_pdf)
    oldpages, oldnorm, oldbodies = extract(baseline_pdf_path)
    pages, normalized, bodies = extract(newpdf)
    proposed = copy.deepcopy(current)
    # All reading searches remain semantically valid at the current revision.
    # If a changed phrase requires a patch, record it explicitly here; never
    # silently choose a shorter convenient phrase.
    patches = {"references": {}, "nodes": {}}
    locations, missing, extensions = [], [], []
    for key, record in proposed["references"].items():
        if record["source"] != "manuscript":
            continue
        old = baseline["references"][key]
        label = record.get("texLabel")
        assert label in newlabels and old.get("texLabel") in oldlabels, (key, label)
        oldmatch = choose(matches(norm(old["search"]), oldnorm, oldbodies),
                          (old["page"] + old["endPage"]) / 2, key + " (old)",
                          oldlabels[old["texLabel"]]["page"])
        assert old["page"] <= oldmatch["page"] <= oldmatch["endPage"] <= old["endPage"], key
        expected = oldmatch["page"] + newlabels[label]["page"] - oldlabels[old["texLabel"]]["page"]
        found = matches(norm(record["search"]), normalized, bodies)
        if not found:
            missing.append({"id": key, "search": record["search"], "label": label})
            continue
        match = choose(found, expected, key + " (new)", newlabels[label]["page"])
        shift = match["page"] - oldmatch["page"]
        record["page"] = max(1, old["page"] + shift)
        record["endPage"] = min(len(pages), max(old["endPage"] + shift, match["endPage"]))
        if old["page"] <= oldlabels[old["texLabel"]]["page"] <= old["endPage"]:
            before = [record["page"], record["endPage"]]
            record["page"] = min(record["page"], newlabels[label]["page"])
            record["endPage"] = max(record["endPage"], newlabels[label]["page"])
            if before != [record["page"], record["endPage"]]:
                extensions.append({"id": key, "before": before,
                                   "after": [record["page"], record["endPage"]], "texLabel": label})
        assert record["page"] <= match["page"] <= match["endPage"] <= record["endPage"]
        locations.append({"id": key, "search": record["search"], "texLabel": label,
                          "oldLabel": oldlabels[old["texLabel"]], "newLabel": newlabels[label],
                          "oldMatch": oldmatch, "newMatches": found, "selectedMatch": match,
                          "page": record["page"], "endPage": record["endPage"]})
    write(out / "missing-searches.json", missing)
    assert not missing, f"Need reviewed phrase patches: {missing}"
    assert len(locations) == 88
    proposed["sources"]["manuscript"].update({
        "edition": "Manuscript revised 11 December 2026: original-data compactness, local homotopy branches and direct collar deductions",
        "pages": len(pages), "sha256": digest(newpdf.read_bytes()), "texSha256": digest(tex.read_bytes())})
    log = logpath.read_text(errors="replace")
    forbidden = ["There were undefined references", "There were undefined citations",
                 "multiply defined", "LaTeX Error:", "Emergency stop"]
    assert not any(token in log for token in forbidden)
    overfull = [float(x) for x in re.findall(r"Overfull \\hbox \(([\d.]+)pt too wide\)", log)]
    write(out / "proposed-reference-patches.json", patches)
    write(out / "proposed-math-references.json", proposed)
    write(out / "compiled-labels.json", newlabels)
    write(out / "extracted-pages.json", pages)

    previews = [
        ("title-abstract", "Abstract"),
        ("initial-weight-cap", "Choose the common exponential weight initially"),
        ("weighted-relative-scale", "On either translated window"),
        ("local-passage-regimes", "Here are the possible coefficient readings"),
        ("local-passage-fixed-labels", "The auxiliary factor is the real axis on both sides"),
        ("local-passage-taming", "On a bounded source window all parameters"),
        ("arbitrary-sequence-bubble", "Bubble extraction in the relative family"),
        ("bubble-rescaling-physical", "Both projections have zero derivative"),
        ("bubble-removal", "Removal of the singularity at infinity"),
        ("composition-literal-preglue", "Composition pregluing and correction"),
        ("frame-choice", "Choice of the frames"),
        ("homotopy-coordinates", "Coordinates near the homotopy preglued maps"),
        ("disc-jets", "The same maps have the required smooth limits"),
        ("parameter-passage", "Matching the extracted levels"),
        ("operator-comparison", "Linearizations at a recovered strip"),
        ("composition-branch", "This branch is the previously chosen family"),
        ("end-branch", "For continuity at a large neck"),
        ("closeness", "The required uniform comparisons"),
        ("topology", "The compactification topology")]
    reasons = {1: ["title-abstract"]}
    for key, phrase in previews:
        found = matches(norm(phrase), normalized, bodies)
        assert found, (key, phrase)
        for item in found:
            for p in range(item["page"], item["endPage"]+1):
                reasons.setdefault(p, []).append(key)
    outside = []
    for page, tags in sorted(reasons.items()):
        name = f"preview-page-{page:02}.png"
        subprocess.run(["/opt/homebrew/bin/magick", "-density", "85", f"{newpdf}[{page-1}]",
                        "-alpha", "remove", str(out / name)], check=True, timeout=60,
                       stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    with pdfplumber.open(newpdf) as doc:
        for number, page in enumerate(doc.pages, 1):
            for char in page.chars:
                x0, y0, x1, y1 = char["x0"], char["top"], char["x1"], char["bottom"]
                if x0 < -1 or y0 < -1 or x1 > page.width+1 or y1 > page.height+1:
                    outside.append({"page": number, "text": char["text"], "bbox": [x0,y0,x1,y1]})
    write(out / "reference-reindex-review.json", {"locations": locations, "rangeExtensions": extensions})
    write(out / "preview-pages.json", reasons)
    receipt = {"baseline": base, "oldPages": len(oldpages), "pages": len(pages),
               "oldTexSha256": digest(original_tex), "oldPdfSha256": digest(original_pdf),
               "texSha256": digest(tex.read_bytes()), "pdfSha256": digest(newpdf.read_bytes()),
               "oldLabelCount": len(oldlabels), "newLabelCount": len(newlabels),
               "allOldLabelsPreserved": True, "numberingChanges": numbering,
               "allManuscriptSearchesMatched": True, "manuscriptSearchCount": len(locations),
               "externalSourcesAndReferencesUnchanged": True, "bibliographyKeysUnchanged": True,
               "marginPreambleUnchanged": True, "overfullBoxesPt": overfull,
               "spansOutsidePage": outside, "activeBindingsPreserved": proposed["nodes"] == current["nodes"],
               "activeBindings": len(active_ids), "inputMathReferencesSha256": digest((root / "blueprint/math-references.json").read_bytes()),
               "helperSha256": digest(helper.read_bytes()),
               "helpersReusedWithoutTopLevelExecution": sorted(wanted),
               "extractor": "pypdf; same NFKD/alphanumeric normalization and header handling as6309",
               "scope": "Read-only reindex/review; no compilation, repository writes, or mathematical acceptance."}
    write(out / "review.json", receipt)
    print(json.dumps({k: receipt[k] for k in ["pages", "oldPages", "oldLabelCount", "newLabelCount", "manuscriptSearchCount", "overfullBoxesPt", "spansOutsidePage"]}))

if __name__ == "__main__":
    main()
