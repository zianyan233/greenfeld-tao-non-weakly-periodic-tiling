#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake build CubeNoWeakPeriod
lake env lean -DwarningAsError=true Probe.lean
