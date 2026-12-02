#!/usr/bin/env python3
"""Build the offline, curated paper blueprint. This does not run Lean."""

import datetime
import argparse
import hashlib
import json
import re
import subprocess
import textwrap
import xml.etree.ElementTree as ET
from collections import Counter
from pathlib import Path
from urllib.parse import urlsplit

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
COLORS = {
    "proved": ("#c8e9ae", "#60953b"),
    "partial": ("#c4e2f3", "#507e9a"),
    "open": ("#ffffff", "#777777"),
    "conditional": ("#e5d9f2", "#8a6ba6"),
}
STATUS_NAMES = {
    "proved": "Formalized", "partial": "Partial",
    "open": "Open", "conditional": "Conditional",
}
SVG_NS = "http://www.w3.org/2000/svg"
XLINK_NS = "http://www.w3.org/1999/xlink"
ET.register_namespace("", SVG_NS)
ET.register_namespace("xlink", XLINK_NS)


def dependency_graph(data):
    quote = lambda value: json.dumps(value, ensure_ascii=False)
    lines = [
        'digraph blueprint {',
        'graph [rankdir=TB, bgcolor="transparent", pad="0.15", nodesep="0.22", ranksep="0.5", outputorder="edgesfirst"];',
        'node [shape=ellipse, style=filled, fontname="Times-Roman", fontsize=13, margin="0.11,0.06", height=0.36, penwidth=1];',
        'edge [color="#999999", arrowsize=0.55, penwidth=0.7];',
    ]
    for node in data["nodes"]:
        fill, stroke = COLORS[node["status"]]
        label = "\n".join(textwrap.wrap(node.get("label", node["title"]), 27))
        tooltip = f'{node["title"]} — {STATUS_NAMES[node["status"]]} · {node["paperLabel"]}'
        attrs = {
            "id": f'node-{node["id"]}', "label": label,
            "fillcolor": fill, "color": stroke,
            "URL": f'#{node["id"]}', "tooltip": tooltip,
        }
        if node["id"] == "target":
            attrs["penwidth"] = "2"
            attrs["shape"] = "box"
        lines.append(f'{quote(node["id"])} [' + ", ".join(f'{key}={quote(value)}' for key, value in attrs.items()) + '];')
    for node in data["nodes"]:
        for dependency in node["needs"]:
            lines.append(f'{quote(dependency)} -> {quote(node["id"])};')
    lines.append('}')
    dot = "\n".join(lines) + "\n"
    (HERE / "dependency_graph.dot").write_text(dot)
    svg = subprocess.run(["dot", "-Tsvg"], input=dot, text=True,
                         capture_output=True, check=True).stdout
    svg = svg[svg.index("<svg"):]
    return svg


def structure(data):
    """Fields that cannot change during ordinary status/evidence maintenance."""
    return {
        'groups': data['meta']['groups'],
        'nodes': [{key: node[key] for key in ('id', 'title', 'group', 'needs')}
                  for node in data['nodes']],
    }


def layout_data(element):
    """Store the locked vector layout as data, not as a second published SVG."""
    return {
        "tag": element.tag,
        "attributes": element.attrib,
        "text": element.text,
        "tail": element.tail,
        "children": [layout_data(child) for child in element],
    }


def layout_element(data):
    element = ET.Element(data["tag"], data["attributes"])
    element.text, element.tail = data["text"], data["tail"]
    element.extend(layout_element(child) for child in data["children"])
    return element


def freeze(data, reason):
    """Explicit structural revision, used only for a user-authorized refreeze."""
    assert reason.strip(), 'Record the explicit user request authorizing this freeze'
    (HERE / 'frozen.json').write_text(json.dumps(structure(data), ensure_ascii=False, indent=2) + '\n')
    layout = layout_data(ET.fromstring(dependency_graph(data)))
    (HERE / 'frozen_layout.json').write_text(json.dumps(layout, ensure_ascii=False, indent=2) + '\n')
    lock = dict(date=data['meta']['freezeDate'], reason=reason,
                nodes=len(data['nodes']), edges=sum(len(n['needs']) for n in data['nodes']),
                files={name:hashlib.sha256((HERE/name).read_bytes()).hexdigest()
                       for name in ('frozen.json','frozen_layout.json')})
    (HERE / 'frozen.lock.json').write_text(json.dumps(lock, indent=2) + '\n')


def fixed_graph(data):
    """Render the locked layout data with current status styling."""
    lock = json.loads((HERE / "frozen.lock.json").read_text())
    for name, digest in lock["files"].items():
        assert hashlib.sha256((HERE / name).read_bytes()).hexdigest() == digest, \
            f"Frozen blueprint changed: {name}"
    inventory = json.loads((HERE / "frozen.json").read_text())
    assert structure(data) == inventory, \
        'Frozen structure changed. Ordinary updates may change statuses/evidence only; a structural revision requires an explicit user-authorized refreeze.'
    frozen = {node["id"]: node for node in inventory["nodes"]}
    assert len(frozen) == len(inventory["nodes"]) == lock["nodes"]
    assert sum(len(node["needs"]) for node in frozen.values()) == lock["edges"]
    live = {node["id"]: node for node in data["nodes"]}
    svg = layout_element(json.loads((HERE / "frozen_layout.json").read_text()))
    groups = svg.findall(f".//{{{SVG_NS}}}g")
    svg_nodes = {group.attrib["id"].removeprefix("node-"): group
                 for group in groups if group.get("class") == "node"}
    assert svg_nodes.keys() == frozen.keys(), "Frozen SVG node mismatch"
    edges = {group.find(f"{{{SVG_NS}}}title").text
             for group in groups if group.get("class") == "edge"}
    expected_edges = {f'{dep}->{node["id"]}'
                      for node in frozen.values() for dep in node["needs"]}
    assert edges == expected_edges, "Frozen SVG edge mismatch"
    for key, group in svg_nodes.items():
        node = live[key]
        fill, stroke = COLORS[node["status"]]
        for tag in ("ellipse", "polygon", "path"):
            for shape in group.iter(f"{{{SVG_NS}}}{tag}"):
                shape.set("fill", fill)
                shape.set("stroke", stroke)
        for link in group.iter(f"{{{SVG_NS}}}a"):
            link.set(f"{{{XLINK_NS}}}title",
                     f'{node["title"]} — {STATUS_NAMES[node["status"]]} · {node["paperLabel"]}')
    rendered = ET.tostring(svg, encoding="unicode") + "\n"
    return rendered


def write_page(template, data, svg):
    payload = json.dumps(data, ensure_ascii=False).replace("<", "\\u003c")
    status_counts = Counter(node["status"] for node in data["nodes"])
    legend = "\n".join(
        f'    <span><i class="key {status}"></i>{label} ({status_counts[status]})</span>'
        for status, label in STATUS_NAMES.items()
    )
    page = template.replace("/*BLUEPRINT_DATA*/", payload)
    page = page.replace("<!--BLUEPRINT_DAG-->", svg)
    page = page.replace("<!--BLUEPRINT_LEGEND-->", legend)
    (HERE / "index.html").write_text(page)
    (HERE / "dependency_graph.svg").write_text(svg)


def add_math_references(data, reference_dir=None):
    """Attach checked reading locations without changing the frozen graph."""
    path = HERE / "math-references.json"
    catalogue = json.loads(path.read_text())
    sources, references, bindings = (catalogue[key] for key in ("sources", "references", "nodes"))
    node_ids = {node["id"] for node in data["nodes"]}
    assert bindings.keys() == node_ids, "Mathematical references must cover exactly the frozen nodes"
    for key, source in sources.items():
        assert source["pages"] > 0 and re.fullmatch(r"[0-9a-f]{64}", source["sha256"])
        # Only the manuscript ships with the repository. External editions retain
        # their checked fingerprints and can be revalidated from a local collection.
        source_path = None
        if source.get("path"):
            source_path = (ROOT / source["path"]).resolve()
            assert source_path.is_relative_to(ROOT), f"Source outside repository: {key}"
        else:
            reference_file = Path(source["referenceFile"])
            assert not reference_file.is_absolute() and ".." not in reference_file.parts
            if reference_dir is not None:
                source_path = (reference_dir / reference_file).resolve()
                assert source_path.is_relative_to(reference_dir)
        if source_path is not None:
            assert source_path.is_file() and source_path.suffix == ".pdf", \
                f"Missing mathematical source: {key} ({source_path})"
            assert hashlib.sha256(source_path.read_bytes()).hexdigest() == source["sha256"], \
                f"Mathematical source changed; recheck its reading locations: {source_path}"
        assert all(source.get(field) for field in ("author", "title", "edition"))
        assert source.get("linkType") in {"none", "page", "pdf"}, f"Missing public link policy: {key}"
        if key == "manuscript":
            assert source["linkType"] == "none" and not source.get("url"), \
                "The manuscript must remain an unlinked citation"
        else:
            url = urlsplit(source.get("url", ""))
            assert source["linkType"] in {"page", "pdf"} and url.scheme == "https" \
                and url.hostname and url.hostname not in {"localhost", "127.0.0.1", "::1"} \
                and not url.fragment, f"Missing public HTTPS source URL: {key}"
        if source.get("tex"):
            tex = (ROOT / source["tex"]).resolve()
            assert tex.is_relative_to(ROOT) and tex.is_file()
            assert hashlib.sha256(tex.read_bytes()).hexdigest() == source["texSha256"], \
                f"Manuscript changed; recheck its reading locations: {source['tex']}"
    for key, ref in references.items():
        assert ref["source"] in sources, f"Unknown mathematical source: {key}"
        source = sources[ref["source"]]
        assert 1 <= ref["page"] <= ref["endPage"] <= source["pages"], \
            f"Invalid PDF page range: {key}"
        assert ref["location"] and ref["search"], f"Missing reading location/search phrase: {key}"
        if ref.get("texLabel"):
            assert "\\label{" + ref["texLabel"] + "}" in (ROOT / source["tex"]).read_text(), \
                f"Missing manuscript label: {key}"
    for node in data["nodes"]:
        binding = bindings[node["id"]]
        keys = binding["references"]
        assert keys and len(keys) == len(set(keys)), f"Missing/duplicate mathematical references: {node['id']}"
        assert all(key in references for key in keys), f"Unknown mathematical reference: {node['id']}"
        assert binding["context"], f"Missing mathematical context: {node['id']}"
        node["mathReferences"] = keys
        node["mathContext"] = binding["context"]
        node["mathReferenceNote"] = binding.get("note", "")
    # Local PDF paths/fingerprints are build-time evidence, not publication links.
    data["mathSources"] = {
        key: {field: source[field] for field in ("author", "title", "edition", "url", "linkType")
              if field in source}
        for key, source in sources.items()
    }
    data["mathReferences"] = references
    data["meta"]["math_reference_digest"] = hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--freeze', metavar='USER_REQUEST',
                        help='Explicitly replace the locked structure/layout after a user-authorized revision')
    parser.add_argument('--reference-dir', type=Path,
                        help='Optionally recheck the external PDF editions in this local directory')
    args = parser.parse_args()
    data = json.loads((HERE / "milestones.json").read_text())
    nodes = {node["id"]: node for node in data["nodes"]}
    assert len(nodes) == len(data["nodes"]), "Duplicate node IDs"
    for alias, targets in data["meta"].get("aliases", {}).items():
        assert alias not in nodes and targets and set(targets) <= nodes.keys(), \
            f"Invalid blueprint bookmark: {alias}"
    visited, active = set(), set()

    def visit(key):
        assert key in nodes, f"Missing dependency: {key}"
        assert key not in active, f"Dependency cycle at {key}"
        if key in visited:
            return
        active.add(key)
        for dependency in nodes[key]["needs"]:
            visit(dependency)
        active.remove(key)
        visited.add(key)

    for node in nodes.values():
        visit(node["id"])
        assert 'current' not in node, 'The frozen diagram has no hidden milestones'
        assert node["status"] in {"proved", "conditional", "partial", "open"}
        assert node["group"] in data["meta"]["groups"]
        assert node["files"] or node["status"] != "proved", f"Missing sources for {node['id']}"
        node["sources"] = []
        for name in node["files"]:
            path = ROOT / name
            assert path.is_file(), f"Missing source: {name}"
            assert path.resolve().is_relative_to(ROOT)
            node["sources"].append({
                "path": name,
                "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
            })
    sections = data["meta"].get("sections", [])
    section_ids = {section["id"] for section in sections}
    for node in nodes.values():
        assert node.get("paper", "foundations") in section_ids
    data["meta"]["generated"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    data["meta"]["source_digest"] = hashlib.sha256((HERE / "milestones.json").read_bytes()).hexdigest()
    add_math_references(data, args.reference_dir.resolve() if args.reference_dir else None)
    template = (HERE / "template.html").read_text()
    assert template.count("/*BLUEPRINT_DATA*/") == 1
    assert template.count("<!--BLUEPRINT_DAG-->") == 1
    assert template.count("<!--BLUEPRINT_LEGEND-->") == 1
    if args.freeze is not None:
        freeze(data, args.freeze)
    svg = fixed_graph(data)
    write_page(template, data, svg)
    print(f"Built the single frozen blueprint: {len(nodes)} nodes, "
          f"{sum(len(n['needs']) for n in nodes.values())} arrows; "
          "all shown. Mathematical references, published sources, DAG and structure/layout lock checked.")


if __name__ == "__main__":
    main()
