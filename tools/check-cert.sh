#!/bin/sh
# Check Cap Lab certificates: the .lean files the website's "Download Lean certificate" buttons give.
#
#   tools/check-cert.sh <certificate.lean> [more files]
#
# For each file: it may import only CapLab.Certificate and may not use sorry, native_decide, new
# axioms or anything that changes how Lean checks proofs; Lean's kernel must then check every
# theorem in it; and its main theorem (`verdict` for a trade, `plan_legal` for a plan) may rely only
# on Lean's three standard axioms (propext, Classical.choice, Quot.sound). Prints the verdict proved.
set -eu
[ $# -ge 1 ] || { echo "usage: tools/check-cert.sh <certificate.lean> [more files]" >&2; exit 2; }
root=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# resolve every path before moving to the repo
files=""
for f in "$@"; do
  [ -f "$f" ] || { echo "not a file: $f" >&2; exit 2; }
  files="$files
$(cd "$(dirname "$f")" && pwd)/$(basename "$f")"
done
cd "$root"
lake build CapLab.Certificate >/dev/null 2>&1 || { lake build CapLab.Certificate; exit 1; }
fail=0
echo "$files" | while IFS= read -r f; do
  [ -n "$f" ] || continue
  name=$(basename "$f")
  # 1. what the file may contain (comments removed first)
  code=$(perl -0777 -pe 's{/-.*?-/}{}gs; s{--[^\n]*}{}g' "$f")
  imports=$(printf '%s\n' "$code" | grep -E '^[[:space:]]*import' | tr -s ' ' || true)
  if [ "$imports" != "import CapLab.Certificate" ]; then
    echo "REFUSED $name: it must import CapLab.Certificate and nothing else" >&2; echo 1 >"$tmp/fail"; continue
  fi
  bad=$(printf '%s\n' "$code" | grep -nwE 'sorry|admit|native_decide|axiom|opaque|unsafe|implemented_by|extern|macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix|set_option|run_cmd|run_tac|run_elab|attribute|instance|initialize|builtin_initialize' || true)
  if [ -n "$bad" ]; then
    echo "REFUSED $name: it uses something a certificate doesn't need:" >&2; echo "$bad" >&2; echo 1 >"$tmp/fail"; continue
  fi
  # 2. Lean checks it, and the main theorem's axioms are printed
  main=""
  grep -q '^theorem verdict ' "$f" && main="CapLabCert.verdict"
  grep -q '^theorem plan_legal ' "$f" && main="CapLabCert.plan_legal"
  [ -n "$main" ] || { echo "REFUSED $name: no verdict or plan_legal theorem" >&2; echo 1 >"$tmp/fail"; continue; }
  cp "$f" "$tmp/Cert.lean"
  printf '\n#print axioms %s\n' "$main" >>"$tmp/Cert.lean"
  start=$(date +%s)
  if ! out=$(lake env lean "$tmp/Cert.lean" 2>&1); then
    echo "FAILED $name:" >&2; echo "$out" >&2; echo 1 >"$tmp/fail"; continue
  fi
  secs=$(( $(date +%s) - start ))
  if printf '%s\n' "$out" | grep -qiE "error|sorry"; then
    echo "FAILED $name:" >&2; echo "$out" >&2; echo 1 >"$tmp/fail"; continue
  fi
  ax=$(printf '%s\n' "$out" | grep -E "'$main' (depends on axioms|does not depend on any axioms)" | tail -1 || true)
  if [ -z "$ax" ]; then
    echo "FAILED $name: Lean didn't report the axioms $main uses" >&2; echo 1 >"$tmp/fail"; continue
  fi
  extra=$(printf '%s\n' "$ax" | grep 'depends on axioms' | sed -e 's/.*\[//' -e 's/\].*//' | tr ',' '\n' | tr -d ' ' | grep -v '^$' | grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
  if [ -n "$extra" ]; then
    echo "FAILED $name: $main relies on more than the standard axioms: $extra" >&2; echo 1 >"$tmp/fail"; continue
  fi
  what=$(grep -E '^theorem (verdict|plan_legal) ' "$f" | head -1 | sed -e 's/^theorem [a-z_]* : //' -e 's/ :=.*//')
  echo "OK $name (${secs}s): $what"
done
[ ! -f "$tmp/fail" ]
