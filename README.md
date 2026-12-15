# Population Growth in Multistage Models of Cell Division

This repository contains the Lean 4 formalization of the twelve numbered
results in the paper. The [paper-to-Lean guide](PAPER-TO-LEAN.md) links each
[statement and proof](docs/reference/results.tex) to the corresponding Lean
declarations. Start with [the model](StageGrowth/Model.lean) for the definitions
of stage durations, cell divisions and population counts.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), Git and Python 3.8 or later.
From the root of this repository, run

```sh
lake exe cache get
python3 verification/verify.py
```

The first command downloads cached Mathlib build files. The project pins Lean and
Mathlib to version 4.30.0. The verification script checks the excerpt hashes and
guide links, builds the library and checks which axioms the public proofs use.
It allows only `propext`, `Quot.sound` and `Classical.choice`.

## Comparing the manuscript

If you have the LaTeX source, run

```sh
python3 verification/verify.py --paper /path/to/main.tex
```

This also compares the twelve statement and proof blocks with the recorded
hashes, ignoring comments, whitespace differences and proof badges. The guide
explains how the mathematical statements correspond to the Lean declarations.

The formalization was prepared with assistance from OpenAI Codex.
