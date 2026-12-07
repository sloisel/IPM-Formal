#!/usr/bin/env bash
# Judge Solution against Challenge the way the Palomar registry does: with the
# `lake comparator` that ships in this project's own toolchain.  It checks that
# every theorem named in comparator.json has the same statement in the two
# modules (definitions included), that its proof uses no axiom beyond propext,
# Quot.sound and Classical.choice (so no `sorry`), and that the proof is
# accepted by Lean's kernel and by the toolchain's bundled independent kernels
# (NanoDa and con-ron).  Follows scripts/verify-comparator.sh of the Palomar
# starter template.
#
#   bash scripts/verify-comparator.sh                            # Linux, needs bubblewrap
#   bash scripts/verify-comparator.sh --inadvisably-no-sandbox   # elsewhere
#
# The sandbox protects a checker who judges somebody else's project; without it
# the verdict is the same mathematics, on code that you trust not to tamper
# with the check.
set -euo pipefail

repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

required_commands="lake lean python3"
case " $* " in
  *" --inadvisably-no-sandbox "*) ;;
  *) required_commands="bwrap $required_commands" ;;
esac
for required_command in $required_commands; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "Palomar requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

# Palomar ignores `enable_nanoda` and rejects `external_kernels` in a submitted
# comparator.json: it registers the toolchain's bundled kernels itself.  This
# generated copy does the same, so that this check judges as the registry does.
config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - comparator.json "$config" "$prefix" <<'PY'
import json
import pathlib
import sys

source, destination, prefix = sys.argv[1:]
try:
    config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
except (OSError, UnicodeError, json.JSONDecodeError) as error:
    print(f"error: cannot read valid Comparator config {source}: {error}", file=sys.stderr)
    raise SystemExit(1)
if not isinstance(config, dict):
    print(f"error: {source} must contain one JSON object", file=sys.stderr)
    raise SystemExit(1)
if "external_kernels" in config:
    print(f"error: {source}: external_kernels is not a submitter field; Palomar rejects it", file=sys.stderr)
    raise SystemExit(1)
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY

lake exe cache get
lake comparator --config "$config" "$@"
