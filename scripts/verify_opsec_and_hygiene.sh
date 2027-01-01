#!/usr/bin/env bash
# Automated pre-push OPSEC, citation, Lean static hygiene, and editorial gatekeeper.
# Zero heavy computation: runs in under 2 seconds locally or in GitHub Actions.
set -euo pipefail

ALLOW_WIP_LEAN_DOCSTRINGS=0
SKIP_LEAN=0
for arg in "$@"; do
  case "$arg" in
    --allow-wip-lean-docstrings)
      ALLOW_WIP_LEAN_DOCSTRINGS=1
      ;;
    --skip-lean)
      SKIP_LEAN=1
      ;;
    -h|--help)
      cat <<'EOF'
Usage: bash scripts/verify_opsec_and_hygiene.sh [--allow-wip-lean-docstrings] [--skip-lean]

Checks all public-facing repository files (including verifiers/, CITATION.cff,
palomar/, and .github/) for:
  1. Leaked server IPs, root/user SSH logins, hostnames, or hardcoded /tmp/ paths
  2. Internal working codenames and non-independent work affiliations
  3. Lean 4 static hygiene (leading `module` header; zero sorry/admit/native_decide/custom axiom)
  4. LaTeX citation integrity (every \cite{...} key exists in references.bib)
  5. README.md link validity and editorial standards (no hype words, no em dashes, no tier badges)
  6. YAML syntax validity for CITATION.cff, palomar/formalization.yaml, and .github/workflows/ci.yml
  7. .gitignore protection against staging notes/, .lake/, and LaTeX build artifacts

Options:
  --allow-wip-lean-docstrings  Report internal codenames inside lean/ and lean_mbp2/
                               comments as warnings instead of hard failures (for
                               pre-consolidation scaffold checks only; NEVER use for push).
  --skip-lean                  Skip lean* directories and Lean static checks (for auditing
                               non-Lean files while Lean consolidation is in progress;
                               NEVER use for push).
EOF
      exit 0
      ;;
    *)
      echo "Unknown option: $arg" >&2
      exit 2
      ;;
  esac
done

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PY=""
for cand in python3.12 python3.11 python3.10 python3; do
  if command -v "$cand" >/dev/null 2>&1; then
    PY="$cand"
    break
  fi
done
if [[ -z "$PY" ]]; then
  echo "FAIL: python3 is required." >&2
  exit 1
fi

"$PY" -B - "$ROOT" "$ALLOW_WIP_LEAN_DOCSTRINGS" "$SKIP_LEAN" <<'PY'
import os
import re
import subprocess
import sys
from pathlib import Path

root = Path(sys.argv[1])
allow_wip_lean_docs = bool(int(sys.argv[2]))
skip_lean = bool(int(sys.argv[3]))

failures = []
warnings = []

EXCLUDED_DIRS = {"notes", ".lake", ".git", "__pycache__"}
EXCLUDED_FILES = {
    Path("scripts/verify_opsec_and_hygiene.sh"),
    Path("main.pdf"),
    Path("main.aux"),
    Path("main.log"),
    Path("main.blg"),
    Path("main.bbl"),
    Path("main.out"),
}
TEXT_EXTS = {
    ".md", ".tex", ".bib", ".lean", ".toml", ".json", ".yml", ".yaml",
    ".cff", ".sh", ".py", ".txt", ".cpp", ".h", ".hpp", ".c", ".cc",
    ".log", ".out", ".csv", "",
}

def iter_public_files():
    for dirpath, dirnames, filenames in os.walk(root):
        rel_dir = Path(dirpath).relative_to(root)
        def keep_dir(d: str) -> bool:
            if d in EXCLUDED_DIRS:
                return False
            if skip_lean and rel_dir == Path(".") and (d == "lean" or d.startswith("lean_")):
                return False
            return True
        dirnames[:] = sorted(d for d in dirnames if keep_dir(d))
        for fn in sorted(filenames):
            p = Path(dirpath) / fn
            rel = p.relative_to(root)
            if rel in EXCLUDED_FILES:
                continue
            if p.suffix.lower() not in TEXT_EXTS:
                continue
            yield rel, p

def strip_lean_comments_and_strings(src: str) -> str:
    out, i, n = [], 0, len(src)
    depth, line_c, in_str = 0, False, False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if line_c:
            if ch == "\n":
                line_c = False
                out.append("\n")
            i += 1
        elif depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append("\n")
                i += 2
            elif ch == '"':
                in_str = False
                out.append('""')
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                i += 1
        elif ch == "-" and nxt == "-":
            line_c = True
            i += 2
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        elif ch == '"':
            in_str = True
            i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)

# 1 & 2. OPSEC, internal codenames, hostnames, work affiliations, and /tmp/ paths
ip_pat = re.compile(
    r"(?:(?<![.\w])(?:\d{1,3}\.){3}\d{1,3}(?![.\w])|\broot@[A-Za-z0-9._-]+|\bjameskurz@[A-Za-z0-9._-]+)"
)
affil_pat = re.compile(
    r"\b(?:Filecoin|Protocol Labs|SpiderOak|FilOne|LeaseWise|jameskurz-filecoin)\b",
    re.IGNORECASE,
)
hostname_pat = re.compile(
    r"\b(?:turin|epyc|mbp2|verda)\b",
    re.IGNORECASE,
)
codename_pat = re.compile(
    r"\b(?:OPUS(?:[-_]?[0-9A-Z]+)?|ASTRA(?:[-_]?[0-9A-Z]+)?|NEON(?:[-_]?[0-9A-Z]+)?|"
    r"WAVE(?:[-_]?[0-9A-Z]+)?|BAG-[0-9A-Z]+|TURIN(?:[-_][0-9A-Z]+)?|EPYC(?:[-_][0-9A-Z]+)?|"
    r"PUB-\d+[A-Z]?|PREP-\d+[A-Z]?|ASSEMBLE-\d+[A-Z]?|DRAFT-\d+[A-Z]?|GAP-\d+[A-Z]?|"
    r"AUDIT-\d+[A-Z]?|CITE-\d+[A-Z]?|LEAN-\d+[A-Z]?|POLISH-\d+[A-Z]?|ARCHIVE-\d+[A-Z]?|"
    r"Paper 1B)\b"
)
tmp_pat = re.compile(r"(?<![A-Za-z0-9_])/tmp/[A-Za-z0-9._/-]*")

lean_docstring_hits = []
public_files = list(iter_public_files())

for rel, p in public_files:
    try:
        text = p.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        continue
    is_lean = rel.suffix == ".lean"
    for lineno, line in enumerate(text.splitlines(), 1):
        if ip_pat.search(line):
            failures.append(f"[OPSEC-IP] {rel}:{lineno}: {line.strip()}")
        if affil_pat.search(line):
            failures.append(f"[OPSEC-AFFIL] {rel}:{lineno}: {line.strip()}")
        if tmp_pat.search(line):
            failures.append(f"[OPSEC-TMP] {rel}:{lineno}: {line.strip()}")
        mh = hostname_pat.search(line)
        if mh:
            msg = f"[OPSEC-HOST] {rel}:{lineno} ({mh.group(0)}): {line.strip()}"
            if is_lean and allow_wip_lean_docs:
                lean_docstring_hits.append(msg)
            else:
                failures.append(msg)
        m = codename_pat.search(line)
        if m:
            msg = f"[OPSEC-CODENAME] {rel}:{lineno} ({m.group(0)}): {line.strip()}"
            if is_lean and allow_wip_lean_docs:
                lean_docstring_hits.append(msg)
            else:
                failures.append(msg)

if lean_docstring_hits:
    warnings.append(
        f"{len(lean_docstring_hits)} internal codename hit(s) remain in WIP Lean docstrings "
        f"(must be scrubbed before push; sample: {lean_docstring_hits[0]})"
    )

# 3. Lean 4 static hygiene (module header, zero sorry/admit/native_decide/custom axiom)
lean_files = [
    (rel, p) for rel, p in public_files
    if rel.suffix == ".lean" and rel.parts[0].startswith("lean")
]
if not skip_lean:
    for d in sorted(root.iterdir()):
        if d.is_dir() and d.name.startswith("lean_"):
            msg = f"[OPSEC-DIR] temporary Lean directory `{d.name}/` must be consolidated into `lean/` before push"
            if allow_wip_lean_docs:
                warnings.append(msg)
            else:
                failures.append(msg)
# Allow PalomarChallenge.lean to contain deliberate `sorry` placeholders required by Palomar's
# Challenge/Solution Comparator interface; enforce zero `sorry`/`admit`/`native_decide`/custom axiom
# across PalomarSolution.lean and every library/audit file.
PALOMAR_CHALLENGE_REL = Path("lean/PalomarChallenge.lean")
bad_tok_re = re.compile(r"\b(?:sorry|admit|native_decide)\b")
bad_tok_challenge_re = re.compile(r"\b(?:admit|native_decide)\b")
custom_ax_re = re.compile(
    r"^\s*(?:(?:private|protected|public|noncomputable|unsafe)\s+)*axiom\s+([A-Za-z_][A-Za-z0-9_'.]*)"
)

for rel, p in lean_files:
    raw = p.read_text(encoding="utf-8")
    first_nonempty = next((ln.strip() for ln in raw.splitlines() if ln.strip()), "")
    if first_nonempty != "module" and not first_nonempty.startswith("module "):
        failures.append(f"[LEAN-MODULE] {rel}: missing leading `module` header (found {first_nonempty!r})")
    cleaned = strip_lean_comments_and_strings(raw)
    tok_re = bad_tok_challenge_re if rel == PALOMAR_CHALLENGE_REL else bad_tok_re
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        m = tok_re.search(line)
        if m:
            failures.append(f"[LEAN-SORRY] {rel}:{lineno}: forbidden token `{m.group(0)}` in code")
        m_ax = custom_ax_re.search(line)
        if m_ax:
            failures.append(f"[LEAN-AXIOM] {rel}:{lineno}: custom axiom `{m_ax.group(1)}`")

# 4. LaTeX citation integrity against references.bib
bib_path = root / "references.bib"
if bib_path.is_file():
    bib_text = bib_path.read_text(encoding="utf-8")
    bib_keys = set(re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", bib_text))
    cite_re = re.compile(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}")
    tex_files = [root / "main.tex"] + sorted((root / "sections").glob("*.tex"))
    for tf in tex_files:
        if not tf.is_file():
            continue
        t_text = tf.read_text(encoding="utf-8")
        for lineno, line in enumerate(t_text.splitlines(), 1):
            code_part = line.split("%", 1)[0]
            for m in cite_re.finditer(code_part):
                for raw_key in m.group(1).split(","):
                    key = raw_key.strip()
                    if key and key not in bib_keys:
                        failures.append(
                            f"[CITE-MISSING] {tf.relative_to(root)}:{lineno}: key `{key}` not in references.bib"
                        )
else:
    failures.append("[CITE-MISSING] references.bib not found")

# 5. README.md broken local links and editorial standards
readme_path = root / "README.md"
if readme_path.is_file():
    readme_text = readme_path.read_text(encoding="utf-8")
    hype_re = re.compile(r"\b(?:breakthrough|revolutionary|game-changing|next-generation)\b", re.IGNORECASE)
    badge_re = re.compile(r"(?:img\.shields\.io|Preprint\s*·|Zenodo v\d+\s*·\s*Archived|Verification tier)", re.IGNORECASE)
    for lineno, line in enumerate(readme_text.splitlines(), 1):
        mh = hype_re.search(line)
        if mh:
            failures.append(f"[EDITORIAL-HYPE] README.md:{lineno}: banned word `{mh.group(0)}`")
        if "\u2014" in line:
            failures.append(f"[EDITORIAL-EMDASH] README.md:{lineno}: em dash found in README.md")
        if badge_re.search(line):
            failures.append(f"[EDITORIAL-BADGE] README.md:{lineno}: scorecard/badge pattern found")
    for m in re.finditer(r"\[[^\]]+\]\(([^)]+)\)", readme_text):
        target = m.group(1).strip()
        if target.startswith(("http://", "https://", "mailto:", "#")):
            continue
        target_path = target.split("#", 1)[0]
        if target_path and not (root / target_path).exists():
            failures.append(f"[LINK-BROKEN] README.md: local link target `{target_path}` does not exist")
else:
    failures.append("[README-MISSING] README.md not found")

# 6. YAML validation for CITATION.cff, formalization.yaml, and CI workflow
yaml_targets = [
    root / "CITATION.cff",
    root / "palomar" / "formalization.yaml",
    root / "lean" / "formalization.yaml",
    root / ".github" / "workflows" / "ci.yml",
]
for yf in yaml_targets:
    if not yf.is_file():
        failures.append(f"[YAML-MISSING] {yf.relative_to(root)} not found")
        continue
    validated = False
    try:
        import yaml  # type: ignore
        yaml.safe_load(yf.read_text(encoding="utf-8"))
        validated = True
    except ImportError:
        pass
    except Exception as exc:
        failures.append(f"[YAML-INVALID] {yf.relative_to(root)}: {exc}")
        validated = True
    if not validated:
        res = subprocess.run(
            ["ruby", "-ryaml", "-e", "YAML.safe_load(File.read(ARGV[0]))", str(yf)],
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            failures.append(f"[YAML-INVALID] {yf.relative_to(root)}: {res.stderr.strip()}")

# 7. .gitignore allowlist hygiene check
gi_path = root / ".gitignore"
if gi_path.is_file():
    gi_lines = {ln.strip() for ln in gi_path.read_text(encoding="utf-8").splitlines()}
    for required in ("notes/", "*.aux", "*.log", "*.blg", "*.bbl", ".lake/"):
        if required not in gi_lines:
            failures.append(f"[GITIGNORE] missing required pattern `{required}` in .gitignore")
else:
    failures.append("[GITIGNORE] .gitignore not found")

if (root / ".git").exists():
    tracked = subprocess.run(
        ["git", "-C", str(root), "ls-files"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout.splitlines()
    for tf in tracked:
        is_archived_census_log = tf.startswith("verifiers/atom_census/logs/")
        if tf.startswith("notes/") or "/.lake/" in tf or tf.startswith(".lake/") or tf.endswith((".aux", ".blg", ".bbl")):
            failures.append(f"[GIT-TRACKED] forbidden artifact tracked by git: `{tf}`")
        elif tf.endswith(".log") and not is_archived_census_log:
            failures.append(f"[GIT-TRACKED] forbidden artifact tracked by git: `{tf}`")

print(f"Scanned {len(public_files)} public files ({len(lean_files)} Lean files).")
for w in warnings:
    print(f"WARN: {w}")
if failures:
    print(f"FAILED with {len(failures)} issue(s):", file=sys.stderr)
    for f in failures:
        print(f"  {f}", file=sys.stderr)
    sys.exit(1)

if warnings:
    print("PASS (scaffold checks clean; resolve WARN items before public push).")
else:
    print("ALL OPSEC, CITATION, EDITORIAL, AND LEAN HYGIENE CHECKS PASSED.")
PY
