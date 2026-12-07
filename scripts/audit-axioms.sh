#!/usr/bin/env bash
# Check the whole development, not only the theorems of the challenge: every
# constant declared in the modules `Formal.*` and `Solution` (definitions,
# theorems, instances and the auxiliary declarations that Lean generates) must
# depend on no axiom other than propext, Classical.choice and Quot.sound.  A
# `sorry` is the axiom `sorryAx`, so this is also the check that there is none.
#
# Run from anywhere, after `lake build`:  bash scripts/audit-axioms.sh
#
# The Lean file is written to a temporary directory because it is not a module
# of the project (it has to see the proofs, which a `module` import hides).
set -euo pipefail
cd "$(dirname "$0")/.."

directory=$(mktemp -d "${TMPDIR:-/tmp}/ipm-audit.XXXXXX")
trap 'rm -rf "$directory"' EXIT
cat > "$directory/Audit.lean" <<'LEAN'
import Solution

open Lean Elab Command in
elab "#audit_axioms" : command => do
  let env ← getEnv
  let standard : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let ours (c : Name) : Bool :=
    match env.getModuleIdxFor? c with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      (`Formal).isPrefixOf m || m == `Solution
    | none => false
  let consts := env.constants.toList.filterMap fun (c, _) => if ours c then some c else none
  if consts.length < 1000 then
    throwError "axiom audit: only {consts.length} constants found; the development was not loaded"
  -- `collectAxioms` reads the axioms that Lean records for each declaration when it
  -- compiles its module, so this loop is cheap
  let mut bad : Array (Name × Array Name) := #[]
  for c in consts do
    let axioms ← liftCoreM <| collectAxioms c
    let extra := axioms.filter fun a => !standard.contains a
    if extra.size > 0 then bad := bad.push (c, extra)
  if bad.size > 0 then
    throwError "axiom audit: {bad.size} declarations use nonstandard axioms, among them {bad.toList.take 20}"
  logInfo m!"axiom audit: {consts.length} constants of the development depend only on {standard}"

#audit_axioms
LEAN

lake env lean "$directory/Audit.lean"
