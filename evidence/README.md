# Audit evidence

The five `*-audit.txt` files preserve axiom-output excerpts supplied by the researcher in the conversation on 27 November 2026, after local compilation using Lean 4.36.0 and Mathlib 4.36.0. The first file was already present in v0.4; the four added files recover the remaining 31 audit lines from the successful runs, not from source-based predictions. These are excerpts, not full raw terminal transcripts or new independent build logs.

Run `python verify.py --evidence-only` to check exact declaration coverage and the allowed axiom sets alongside source SHA-256 checks. Run `python verify.py --mathlib /path/to/mathlib4` in a prepared checkout for a fresh build and full per-module output logs.
