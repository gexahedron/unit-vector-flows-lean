"""Render the single temporary workflow; unresolved pins require --allow-template."""
import argparse
import hashlib
import json
from pathlib import Path
import textwrap

from warm_control import validate_pins

HERE = Path(__file__).resolve().parent
YAML = """name: Warm one trine publication PR 6e3577

# Temporary dependency transport only. Remove this file before adding the proof.
on:
  pull_request:
    types: [opened, synchronize, reopened]
    branches: [main]
    paths:
      - '.github/workflows/trine-publication-warm-6e3577.yml'

permissions:
  contents: read
  actions: read

concurrency:
  group: trine-publication-warm-6e3577-${{ github.ref }}
  cancel-in-progress: false

jobs:
  warm:
    if: github.head_ref == '%BRANCH%' && github.event.pull_request.head.repo.full_name == github.repository && github.event.pull_request.base.repo.full_name == github.repository && github.event.pull_request.base.ref == 'main' && github.event.pull_request.draft
    runs-on: ubuntu-24.04
    timeout-minutes: 90
    env:
      GH_TOKEN: ${{ github.token }}
      PYTHONDONTWRITEBYTECODE: '1'
    steps:
      - uses: actions/checkout@v4
        with:
          ref: ${{ github.event.pull_request.head.sha }}
          fetch-depth: 0
          filter: blob:none
          persist-credentials: false
      - uses: actions/setup-python@v5
        with:
          python-version: '3.12'
      - name: Authenticate immutable dependency exporter and publication scope
        shell: bash
        run: |
          mkdir -p .lean-ci
          cat > .lean-ci/publication-warm-6e3577.py <<'TRINE_WARM_CONTROL_6E3577'
%CONTROL%
          TRINE_WARM_CONTROL_6E3577
          cat > .lean-ci/publication-warm-pins-6e3577.json <<'TRINE_WARM_PINS_6E3577'
%PINS%
          TRINE_WARM_PINS_6E3577
          python3 -B .lean-ci/publication-warm-6e3577.py authenticate
      - name: Reserve space on this disposable hosted runner
        run: sudo rm -rf /usr/share/dotnet /usr/local/lib/android /opt/ghc /opt/hostedtoolcache/CodeQL
      - name: Install pinned compiler and verify complete ABI
        shell: bash
        run: |
          curl --proto '=https' --tlsv1.2 -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -o /tmp/trine-publication-warm-elan-6e3577.sh
          sh /tmp/trine-publication-warm-elan-6e3577.sh -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
          "$HOME/.elan/bin/elan" toolchain install "$(cat lean-toolchain)"
          PATH="$HOME/.elan/bin:$PATH" python3 -B .lean-ci/publication-warm-6e3577.py compiler
      - name: Download exact checkpoint and invoke unchanged main restore
        id: restore
        run: python3 -B .lean-ci/publication-warm-6e3577.py restore
      - name: Save dependency cache only in this publication PR
        id: save
        uses: actions/cache/save@v4
        with:
          path: .lean-ci/cache
          key: ${{ steps.restore.outputs.cache-key }}
      - name: Record saved cache and bound warming provenance
        id: provenance
        if: always() && steps.restore.outcome == 'success' && steps.save.outcome == 'success'
        run: python3 -B .lean-ci/publication-warm-6e3577.py finalize
      - name: Upload bounded warming provenance
        if: always() && steps.provenance.outcome == 'success'
        uses: actions/upload-artifact@v4
        with:
          name: trine-6e3577-publication-warm-${{ github.run_id }}-${{ github.run_attempt }}
          path: .lean-ci/publication-warm-6e3577/review
          compression-level: 6
          retention-days: 30
          if-no-files-found: error
"""


def render(control, pins, allow_template=False):
    if allow_template:
        assert pins["own_branch"] == "UNRESOLVED_PUBLICATION_BRANCH"
    else:
        validate_pins(pins)
    assert "TRINE_WARM_CONTROL_6E3577" not in control.splitlines()
    return YAML.replace("%BRANCH%", pins["own_branch"]).replace(
        "%CONTROL%", textwrap.indent(control.rstrip("\n"), "          ")).replace(
        "%PINS%", textwrap.indent(json.dumps(pins, indent=2, sort_keys=True), "          "))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pins", type=Path, default=HERE / "pins.template.json")
    parser.add_argument("--control", type=Path, default=HERE / "warm_control.py")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--allow-template", action="store_true")
    args = parser.parse_args()
    value = render(args.control.read_text(), json.loads(args.pins.read_text()), args.allow_template)
    args.output.write_text(value)
    print(json.dumps({"path": str(args.output), "sha256": hashlib.sha256(value.encode()).hexdigest(),
                      "unresolvedTemplate": args.allow_template, "published": False}))
