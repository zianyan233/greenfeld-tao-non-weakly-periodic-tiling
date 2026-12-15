#!/bin/sh
set -eu
cd "$(dirname "$0")"
lock=/tmp/math-sprint-lean-build.lock
while ! mkdir "$lock" 2>/dev/null; do sleep 2; done
trap 'rmdir "$lock"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
log=build.log
rc=0
{
  printf '$ lean --version\n'
  lean --version &&
  printf '$ lake build\n' &&
  lake build &&
  printf '$ lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean\n' &&
  lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
} > "$log" 2>&1 || rc=$?
printf 'exit=%s\n' "$rc" >> "$log"
cat "$log"
exit "$rc"
