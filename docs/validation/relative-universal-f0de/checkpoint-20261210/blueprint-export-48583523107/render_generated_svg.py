#!/usr/bin/env python3
"""Render an exact generated SVG with installed Inkscape, without modifying it."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import xml.etree.ElementTree as ET


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--svg", type=Path, required=True)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--width", type=int, default=2400)
    parser.add_argument("--area", help="Optional SVG crop rectangle x0:y0:x1:y1")
    args = parser.parse_args()
    svg, output = args.svg.resolve(), args.output.resolve()
    if svg == output or not svg.is_file() or digest(svg) != args.sha256:
        raise SystemExit("Input must be an existing SVG at the exact supplied SHA256, separate from output.")
    if not 100 <= args.width <= 6000:
        raise SystemExit("Choose a bounded output width from 100 to 6000 pixels.")
    root = ET.fromstring(svg.read_bytes())
    if root.tag != "{http://www.w3.org/2000/svg}svg":
        raise SystemExit("Expected an SVG document root.")
    output.parent.mkdir(parents=True, exist_ok=True)
    command = ["/usr/bin/inkscape", str(svg), "--export-type=png",
               "--export-filename=" + str(output), "--export-width=" + str(args.width)]
    command.append("--export-area=" + args.area if args.area else "--export-area-page")
    completed = subprocess.run(command, capture_output=True, timeout=120)
    if completed.returncode or not output.is_file():
        raise SystemExit(completed.stderr.decode("utf-8", "replace") or "Inkscape did not produce a PNG.")
    if digest(svg) != args.sha256:
        raise SystemExit("Source changed during rendering.")
    feature_counts = {name: sum(el.tag == "{http://www.w3.org/2000/svg}" + name for el in root.iter())
                      for name in ["text", "path", "image", "foreignObject", "script", "filter"]}
    receipt = {"schema": "relative-universal-generated-svg-render-v1", "svg": str(svg),
               "svg_sha256": args.sha256, "output": str(output), "output_sha256": digest(output),
               "command": command, "exit_code": completed.returncode,
               "renderer": subprocess.check_output(["/usr/bin/inkscape", "--version"], text=True).strip(),
               "viewBox": root.get("viewBox"), "svg_features": feature_counts,
               "stderr": completed.stderr.decode("utf-8", "replace"), "source_unchanged": True,
               "limitation": "Static SVG rendering only. This does not test index.html, JavaScript interaction, or browser layout. Visual fidelity must be assessed on the produced image and actual SVG features."}
    output.with_suffix(".readback.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
