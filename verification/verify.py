"""Verify the reviewer index, build the library and audit its exported proofs."""
from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "docs/reference/results.tex"
README = ROOT / "PAPER-TO-LEAN.md"
DECL = re.compile(r"^(?:(?:noncomputable|private|protected) )*(def|theorem|lemma|abbrev|structure|instance) (\w+)")
LINK = re.compile(r"\[([^\]]+)\]\(([^)#]+)#L(\d+)\)")
RESULT = re.compile(r"\\begin\{(lemma|theorem|proposition|corollary)\}")


def paper_statements(paper=PAPER):
    statements = {}
    in_comment = False
    for line_no, line in enumerate(paper.read_text().splitlines(), 1):
        active = line.split("%")[0]
        if r"\begin{comment}" in active:
            in_comment = True
        if not in_comment and (match := RESULT.search(active)):
            label = f"{match[1].title()} {len(statements) + 1}"
            statements[label] = line_no
        if r"\end{comment}" in active:
            in_comment = False
    return statements


def statement_and_proof_hashes(statements, paper=PAPER):
    lines = paper.read_text().splitlines()
    result = {}
    for name, line in statements.items():
        end = next(i for i in range(line - 1, len(lines)) if r"\end{proof}" in lines[i])
        # A proof badge at the end of a theorem heading is presentation metadata.
        # Preserve its title and every character of the statement and proof.
        heading = re.sub(r"~?\\leanproofline\{[A-Za-z0-9/]+\}\{[0-9]+(?:-L[0-9]+)?\}(?=\])", "", lines[line - 1])
        heading = re.sub(r"^(\s*\\begin\{(?:lemma|theorem|proposition|corollary)\})\[\]", r"\1", heading)
        block = "\n".join([heading, *lines[line:end + 1]])
        block = re.sub(r"(?<!\\)%[^\n]*", "", block)
        normalized = " ".join(block.split())
        result[name] = hashlib.sha256(normalized.encode()).hexdigest()
    return result


def declarations():
    found = {}
    proofs = []
    for path in sorted((ROOT / "StageGrowth").glob("*.lean")):
        namespace = None
        for line_no, line in enumerate(path.read_text().splitlines(), 1):
            if line.startswith("namespace "):
                namespace = line.split()[1]
            if match := DECL.match(line):
                kind, name = match.groups()
                found[path.relative_to(ROOT).as_posix(), name] = line_no
                if kind in {"theorem", "lemma"} and not line.startswith("private "):
                    proofs.append(f"{namespace}.{name}")
    return found, proofs


def check_index(statements, found):
    visited = set()
    for caption, path, number in LINK.findall(README.read_text()):
        if path == PAPER.relative_to(ROOT).as_posix() and caption in statements:
            expected = statements[caption]
            visited.add(caption)
        elif path == PAPER.relative_to(ROOT).as_posix():
            raise ValueError(f"Unknown paper result {caption}")
        else:
            expected = found[path, caption.strip("`")]
        if expected != int(number):
            raise ValueError(f"Stale link for {caption}: expected {path}#L{expected}")
    if visited != statements.keys():
        raise ValueError(f"Missing results: {statements.keys() - visited}")


def audit(proofs):
    # Reject sorryAx and any new axiom, including those inherited from dependencies.
    # Propositional extensionality, quotient soundness and choice are Lean's
    # standard logical axioms for classical mathematics in Mathlib.
    allowed = {"propext", "Quot.sound", "Classical.choice"}
    with tempfile.TemporaryDirectory() as temp:
        path = Path(temp) / "Audit.lean"
        path.write_text("import StageGrowth\n" + "".join(f"#print axioms {name}\n" for name in proofs))
        output = subprocess.check_output(["lake", "env", "lean", str(path)], cwd=ROOT, text=True)
    records = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", output)
    if {name for name, _ in records} != set(proofs):
        raise ValueError(f"Incomplete axiom report:\n{output}")
    for name, items in records:
        unexpected = {a.strip() for a in items.split(",") if a.strip()} - allowed
        if unexpected:
            raise ValueError(f"{name} uses {unexpected}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--paper", type=Path, help="also check a working manuscript against the reviewed excerpts")
    args = parser.parse_args()
    statements = paper_statements()
    recorded = json.loads((ROOT / "verification/paper-source.json").read_text())
    for paper in [PAPER] + ([args.paper] if args.paper else []):
        current = statement_and_proof_hashes(paper_statements(paper), paper)
        if current != recorded:
            changed = sorted(name for name in current.keys() | recorded.keys()
                             if current.get(name) != recorded.get(name))
            raise ValueError(f"{paper}: review the changed statements or proofs for {changed}.")
    found, proofs = declarations()
    check_index(statements, found)
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    audit(proofs)
    print(f"Checked links for {len(statements)} paper results and axiom dependencies of {len(proofs)} public proofs.")
