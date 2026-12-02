#!/bin/bash
set -eu
cd "$(dirname "$0")"

# Prefer the pinned elan toolchain bin if installed locally; otherwise fall back
# to whatever lake/lean is already on PATH (e.g. elan shims, Nix, or CI).
tc_name="$(sed 's,/,--,g; s,:,---,g' lean-toolchain)"
tc_dir="${ELAN_HOME:-$HOME/.elan}/toolchains/$tc_name/bin"
if [ -d "$tc_dir" ]; then
  export PATH="$tc_dir:$PATH"
fi

if [ -n "${VUF_LEAN_PACKAGES:-}" ]; then
  # Offline mode: link a prebuilt Mathlib package tree read-only into .lake/packages
  # (supports either a project's .lake/packages directory or a standalone mathlib4 checkout).
  cache="$VUF_LEAN_PACKAGES"
  pkg_root=".lake/packages"
  mkdir -p "$pkg_root"
  if [ -d "$cache/mathlib/.lake/build/lib/lean" ]; then
    for pkg in "$cache"/*; do
      [ -d "$pkg" ] || continue
      name="${pkg##*/}"
      target="$pkg_root/$name"
      if [ -L "$target" ] && [ ! -e "$target" ]; then
        rm -f "$target"
      fi
      [ -e "$target" ] || ln -s "$(cd "$pkg" && pwd -P)" "$target"
    done
  elif [ -d "$cache/.lake/build/lib/lean" ] && [ -d "$cache/.lake/packages" ]; then
    target="$pkg_root/mathlib"
    if [ -L "$target" ] && [ ! -e "$target" ]; then
      rm -f "$target"
    fi
    [ -e "$target" ] || ln -s "$(cd "$cache" && pwd -P)" "$target"
    for pkg in "$cache/.lake/packages"/*; do
      [ -d "$pkg" ] || continue
      name="${pkg##*/}"
      target="$pkg_root/$name"
      if [ -L "$target" ] && [ ! -e "$target" ]; then
        rm -f "$target"
      fi
      [ -e "$target" ] || ln -s "$(cd "$pkg" && pwd -P)" "$target"
    done
  else
    echo "VUF_LEAN_PACKAGES must point to a prebuilt Mathlib .lake/packages directory or mathlib4 checkout root." >&2
    exit 1
  fi
  lake build
else
  # Standard clean-room Lake build using the pinned [[require]] mathlib dependency.
  if [ ! -f ".lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
    lake exe cache get
  fi
  lake build
fi

lake env lean Axioms.lean
