"""Build the Lean 4 project and verify axioms for all 116 public declarations."""
import json
import os
from pathlib import Path
import re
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
tc = Path.home() / ".elan/toolchains" / pin.replace("/", "--").replace(":", "---") / "bin/lean"
if tc.exists():
    raw_version = subprocess.check_output([tc, "--version"], text=True).strip()
    m_ver = re.search(r"Lean \(version ([^,]+),.*commit ([0-9a-f]+)", raw_version)
    version = f"Lean {m_ver.group(1)} (commit {m_ver.group(2)[:12]})" if m_ver else pin
else:
    version = pin

cache = LEAN / Path(os.environ.get("VUF_LEAN_PACKAGES", ".lake/packages"))
git_rev = subprocess.run(
    ["git", "-C", str(cache / "mathlib"), "rev-parse", "HEAD"],
    capture_output=True, text=True,
)
if git_rev.returncode == 0 and git_rev.stdout.strip():
    revision = git_rev.stdout.strip()
else:
    # Fallback when prebuilt mathlib cache lacks .git metadata or Seatbelt blocks git
    prev = ROOT / "results/lean.json"
    revision = json.loads(prev.read_text()).get("mathlib_revision", "unknown") if prev.exists() else "unknown"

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
