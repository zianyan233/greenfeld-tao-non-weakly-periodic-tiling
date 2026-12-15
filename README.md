# A cubic tiling that is not weakly periodic

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25224782.svg)](https://doi.org/10.5281/zenodo.25224782)

**Yuanhongde Wang** · Independent preprint · December 2026

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Proof](PROOF.md) · [Source question](TARGET.md) · [Proof checks](REVIEW.md)

Greenfeld and Tao [asked in §10.5, Question 10.7](https://arxiv.org/pdf/2211.15847v3#page=48)
whether a level-one translational tiling can fail to be weakly periodic.
**Yes.** For every dimension `d ≥ 3`, the cube `{0,1}^d` has a translation set containing
the origin but missing a positive multiple of every nonzero integer direction.
A singly periodic piece containing the origin would contain a whole lattice line.

The construction colors factorial bands and shifts disjoint families of coordinate
tubes. The same cube also admits a fully periodic tiling. The obstruction applies
to a particular translation set, not to all tilings by the tile.

## Verification

[Lean source](lean/CubeNoWeakPeriod.lean) · [Axiom probes](lean/Probe.lean) · [Lean check log](lean/build.log) · [Exact Python checks](verification/verify.py) · [Replay log](verification/verify.log)

The Lean theorem `CubeNoWeakPeriod.annals_question_10_7` proves existence of a finite tile and
a translation set giving a tiling of the integer lattice in dimension three
that is not a finite disjoint union of singly periodic pieces.
The formal `no_line` lemma states that some integer multiple is missing;
the positive multiplier in all dimensions is proved in the paper.

With Python 3 and Elan, run from the repository root:

```sh
python3 verification/verify.py
cd lean
lake exe cache get
lake build CubeNoWeakPeriod
lake env lean -DwarningAsError=true Probe.lean
```

The project pins Lean 4.33.1 and Mathlib 4.33.1. The cache download can be
skipped in a provisioned checkout. The six probes should report no axioms
outside `propext`, `Classical.choice` and `Quot.sound`. The finite Python checks
are regressions, not a proof of the unbounded theorem. To regenerate the
paper, run `pdflatex -no-shell-escape -halt-on-error main.tex` twice in `paper/`.

## Provenance

AI assisted with the construction, writing, formalization and checking.
Internal checks are not external peer review. The cited Annals article is the
source of the question, not a publication venue for this preprint.
See [citation metadata](CITATION.cff) and the [MIT license](LICENSE).

**Problem Source:** [Annals of Mathematics 2024 · Greenfeld and Tao, §10.5, Question 10.7](https://arxiv.org/pdf/2211.15847v3#page=48).
