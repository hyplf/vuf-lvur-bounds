#!/bin/bash
set -eu
cd "$(dirname "$0")"
# Lake builds only our library. Expose the already compiled dependency modules
# in its local search directory, so the shared package trees stay read-only.
# Supports both layouts for VUF_LEAN_PACKAGES:
#   (1) a project's .lake/packages directory containing mathlib/.lake/build/lib/lean
#   (2) a standalone mathlib4 checkout root containing .lake/build/lib/lean and .lake/packages
cache=${VUF_LEAN_PACKAGES:-.lake/packages}
pkg_dirs=()
if [ -d "$cache/mathlib/.lake/build/lib/lean" ]; then
  for pkg in "$cache"/*; do
    [ -d "$pkg/.lake/build/lib/lean" ] && pkg_dirs+=("$pkg/.lake/build/lib/lean")
  done
elif [ -d "$cache/.lake/build/lib/lean" ] && [ -d "$cache/.lake/packages" ]; then
  pkg_dirs+=("$cache/.lake/build/lib/lean")
  for pkg in "$cache/.lake/packages"/*; do
    [ -d "$pkg/.lake/build/lib/lean" ] && pkg_dirs+=("$pkg/.lake/build/lib/lean")
  done
else
  echo "Set VUF_LEAN_PACKAGES to a matching prebuilt Mathlib .lake/packages directory or mathlib4 checkout root." >&2
  exit 1
fi
out=.lake/build/lib/lean
mkdir -p "$out"
for lib in "${pkg_dirs[@]}"; do
  lib=$(cd "$lib" && pwd -P)
  for item in "$lib"/*; do
    target="$out/${item##*/}"
    [ -e "$target" ] || ln -s "$item" "$target"
  done
done
tc="$HOME/.elan/toolchains/$(sed 's,/,--,g; s,:,---,g' lean-toolchain)/bin"
export PATH="$tc:$PATH"
lake build
lake env lean Axioms.lean
