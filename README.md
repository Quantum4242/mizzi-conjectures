# Cycle Packings in TF-Cousins and Unstable Asymmetric Graphs

**[alphaXiv AI Track — revised English manuscript](https://www.alphaxiv.org/abs/2612.mizzi-cycle-packing-conjectures)** (public research note; not peer reviewed). The original GitHub research release and formal verification records are retained; the alphaXiv manuscript includes subsequent editorial and disclosure updates.

**Research release v0.5 — 27 November 2026.**

## Results

For finite connected simple undirected graphs:

1. Two non-isomorphic graphs with isomorphic canonical double covers have an odd `k >= 3` for which one contains two vertex-disjoint `C_k` and the other contains `C_(2k)`.
2. An unstable asymmetric graph contains a packing of one `C_k` and `(p-1)/2` pairwise vertex-disjoint `C_(2k)`, for some odd prime `p` and odd `k >= 3`.

These address Section 7 of [Mizzi, arXiv:2603.27559v4](https://arxiv.org/html/2603.27559v4). The second is stronger than mere coexistence of the two cycles. The restriction to connected graphs is explicit; the second theorem is not a claim about all unstable graphs. All cycles are ordinary simple cycles, not necessarily induced.

## Contents

- `paper/paper-en.pdf`, `paper/paper-zh.pdf`: English and Chinese manuscripts.
- `paper/figures/*.tex`: three exact TikZ diagrams shared by both manuscripts. The cycle illustrations depict selected local lift edges, not full theorem examples.
- `paper/*.tex`: editable LaTeX source (English: pdfLaTeX; Chinese: XeLaTeX with ctex and AR PL SungtiL GB / AR PL KaitiM GB TrueType fonts).
- `lean/*.lean`: six files copied byte-for-byte from the user's final uploaded archive.
- `SHA256SUMS`: SHA-256 for the six source files.
- `verify.py`: cross-platform build/audit helper for a prepared Mathlib checkout.
- `REVIEW.md`: scope, verification evidence and literature notes.
- `evidence/`: all 82 audit-output excerpts from the reported local runs, with provenance.

## Formalization

| Module (dependency order) | Audit commands |
| --- | ---: |
| MizziPrimeQuotient | 45 |
| MizziPrimeLift | 6 |
| MizziFinal2Fixed | 10 |
| MizziFirstReduction | 7 |
| MizziFirstTwoPower | 8 |
| MizziFirstFinal | 6 |
| Total | 82 |

Final declarations in namespace `MizziCore`: `original1_final`, `original2_final`, `strengthened2_final`, `full_packing_final`. The user supplied successful local compile/audit outputs for all six modules using Lean 4.36.0 and Mathlib 4.36.0. The sources were statically inspected and hashes checked during packaging. The packager did not run Lean independently. Old “partial”, “uncompiled” and “unproved” comments in archived source files describe earlier development stages, and have intentionally been preserved to keep the original bytes. They do not describe the later user-supplied successful runs.

The archived audit excerpts cover all 82 declarations, including the four endpoints. They can be checked without Lean using `python verify.py --evidence-only`. This checks the archived text and source hashes, not a fresh proof compilation.

## Reproduce

Prerequisites: Git, Python 3, Lean/Lake 4.36.0 (e.g. via elan), and a Mathlib v4.36.0 checkout with dependencies and cache. On a machine with working GitHub connectivity, prepare a separate checkout:

```sh
git clone --branch v4.36.0 --depth 1 https://github.com/leanprover-community/mathlib4.git
cd mathlib4
lake exe cache get
cd ..
```

Check the archive without Lean (run from this repository):

```sh
python verify.py --hash-only
```

Compile against the prepared checkout:

```sh
python verify.py --mathlib /path/to/mathlib4
```

On the user's existing Windows setup:

```powershell
$env:Path = "E:\lean-4.36.0-windows\bin;C:\Program Files\Git\cmd;" + $env:Path
python verify.py --mathlib E:\mathlib4-4.36.0
```

The script checks the toolchain and source hashes, copies missing custom files to the Mathlib root (refuses to overwrite different source bytes), then invokes `lake env lean -o .lake/build/lib/lean/<module>.olean <module>.lean` in the dependency order listed above. It rebuilds custom `.olean` outputs and records logs under `verification-logs/`. It checks the exact audit-name sets and permits only `propext`, `Classical.choice`, and `Quot.sound`. It does not redownload Mathlib. The helper was tested in hash-only mode; the reported Lean results come from the local runs. To avoid Windows resource issues, the base module retains the minimal imports used in the successful local run rather than `import Mathlib`.

## Relation to classical graph coverings

The equal-fiber reflection lift is a special case of permutation voltage graphs (Gross and Tucker, 1977; *Topological Graph Theory*, 1987, Theorem 2.4.3). The unequal-block argument selects a common-size lifted cycle subgraph using the divisibility condition. The focus of this work is the TF-based argument forcing an odd cycle in the moved-orbit quotient and applying the resulting packing to the two conjectures.

## Build manuscripts

```sh
cd paper
pdflatex paper-en.tex
pdflatex paper-en.tex
xelatex paper-zh.tex
xelatex paper-zh.tex
```

## Disclosure

AI assistance was used in mathematical exploration, proofs, Lean implementation, debugging and manuscript drafting. The user conducted local Lean runs. See `REVIEW.md` for verification provenance and literature notes.
