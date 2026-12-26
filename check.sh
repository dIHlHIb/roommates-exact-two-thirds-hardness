#!/bin/sh
set -eu
export LC_ALL=C CC=cc
cd "$(dirname "$0")"
run_lean() {
    lean "$@"
}
work=".verify-$$"
mkdir "$work"
cleanup() {
    rm -f "$work"/*.lean "$work"/*.olean "$work"/log "$work"/out "$work"/bad
    rmdir "$work"
}
trap cleanup 0
trap 'exit 2' HUP INT TERM
cp lean/*.lean "$work/"
cd "$work"
trap 'cd ..; cleanup' 0
export LEAN_PATH=.
run_lean --version >out
grep -E 'version 4\.19\.0([, )]|$)' out
# Scan all modules, including any unlisted addition.
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|axioms_decl|unsafe|implemented_by|native_decide|notation|macro|elab|syntax|opaque|extern|partial|postulate|sorryAx|run_tac|infix|prefix|postfix)([^[:alnum:]_]|$)|#eval' ./*.lean; then
    echo 'Forbidden source token' >&2
    exit 1
fi
set -- Match Profile Start Upper Helpers Clause FanKeys Blockers Five Six Combine Exact
expected=$#
files=$(find . -type f -name '*.lean' | wc -l)
test "$files" -eq "$expected"
: >log
for mod do
    if ! run_lean -j1 -o "$mod.olean" "$mod.lean" >out 2>&1; then
        cat out
        exit 1
    fi
    cat out
    cat out >>log
done
awk '
/ does not depend on any axioms$/ { next }
/ depends on axioms: \[/ {
  sub(/^.* depends on axioms: \[/, "")
  if (!sub(/\]$/, "")) exit 1
  n=split($0, names, ", ")
  for (i=1; i<=n; i++)
    if (names[i]!="propext" && names[i]!="Classical.choice" && names[i]!="Quot.sound") exit 1
  next
}
NF {exit 1}
' log
for name in Room.strict Room.complete Room.first Room.census Room.Can.add Room.cap Room.save Room.privateUse Room.falseUse Room.blocked Room.five Room.six Room.allStarts Room.unsatisfiable Room.uniqueOptimum Room.yes Room.no Room.endpoint Room.positiveValue Room.oppositeValue Room.boundaryExample; do
    grep -F "'$name' " log >/dev/null
done
mutate() {
    sed "$2" "$1.lean" >Mutant.lean
    if cmp -s "$1.lean" Mutant.lean; then echo "No change for $3"; exit 1; fi
    if run_lean -j1 Mutant.lean >bad 2>&1; then echo "Unexpected success for $3"; exit 1; fi
    grep -E '^Mutant.lean:[0-9]+:[0-9]+: error:' bad >/dev/null || { cat bad; exit 1; }
    if grep -Ei 'timeout|memory|stack overflow|unknown module|unknown package|object file|interrupted' bad; then exit 1; fi
    echo "Rejected $3"
}
mutate Exact 's/Optimum positive 17/Optimum positive 16/' 'satisfiable value 16'
mutate Exact 's/Optimum opposite 22/Optimum opposite 21/' 'unsatisfiable value 21'
mutate Exact 's/Resists positive M 18/Resists positive M 17/' 'resisting 17 gains'
echo PASS
