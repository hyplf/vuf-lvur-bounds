"""Build the Lean 4 project and verify axioms for all 116 public declarations."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
EXPECTED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

axioms_src = (LEAN / "Axioms.lean").read_text()
names = re.findall(r"^#print axioms VUFBounds\.(\w+)", axioms_src, re.M)
assert len(names) == 116, f"Expected 116 declarations in Axioms.lean, found {len(names)}"

cmd = ["bash", "lean/build.sh"]
build = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
report = build.stdout + build.stderr
print(report, end="")
build.check_returncode()

declarations = {}
for name in names:
    match = re.search(rf"'VUFBounds\.{name}' depends on axioms: \[([^\]]+)\]", report)
    assert match, f"Missing axiom report for {name}"
    axioms = [a.strip() for a in match.group(1).split(",")]
    assert set(axioms) <= EXPECTED_AXIOMS and "sorryAx" not in axioms, (name, axioms)
    declarations[name] = axioms

pin = (LEAN / "lean-toolchain").read_text().strip()
elan_home = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan"))
tc = elan_home / "toolchains" / pin.replace("/", "--").replace(":", "---") / "bin/lean"
lean_bin = str(tc) if tc.exists() else shutil.which("lean")
if lean_bin:
    raw_version = subprocess.check_output([lean_bin, "--version"], text=True).strip()
    m_ver = re.search(r"Lean \(version ([^,]+),.*commit ([0-9a-f]+)", raw_version)
    version = f"Lean {m_ver.group(1)} (commit {m_ver.group(2)[:12]})" if m_ver else pin
else:
    version = pin


def resolve_mathlib_revision() -> str:
    env_cache = os.environ.get("VUF_LEAN_PACKAGES")
    candidates = []
    if env_cache:
        p = Path(env_cache)
        if not p.is_absolute():
            p = LEAN / p
        candidates.extend([p / "mathlib", p])
    candidates.append(LEAN / ".lake/packages/mathlib")
    for repo_dir in candidates:
        if (repo_dir / ".git").exists():
            git_rev = subprocess.run(
                ["git", "-C", str(repo_dir), "rev-parse", "HEAD"],
                capture_output=True, text=True,
            )
            if git_rev.returncode == 0 and git_rev.stdout.strip():
                return git_rev.stdout.strip()
    manifest = LEAN / "lake-manifest.json"
    if manifest.exists():
        for pkg in json.loads(manifest.read_text()).get("packages", []):
            if pkg.get("name") == "mathlib" and pkg.get("rev"):
                return pkg["rev"]
    prev = ROOT / "results/lean.json"
    if prev.exists():
        return json.loads(prev.read_text()).get("mathlib_revision", "unknown")
    return "unknown"


revision = resolve_mathlib_revision()

data = {
    "command": "bash lean/build.sh",
    "exit_code": build.returncode,
    "declaration_count": len(declarations),
    "toolchain": version,
    "mathlib_revision": revision,
    "declarations": declarations,
    "source": "lean/VUFBounds.lean",
}
(ROOT / "results/lean.json").write_text(json.dumps(data, indent=2) + "\n")
print(f"Verified all {len(declarations)} public declarations cleanly.")
