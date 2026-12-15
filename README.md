# A cubic tiling that is not weakly periodic

**Answer to Greenfeld–Tao, Annals of Mathematics (2024), Question 10.7: yes.**
For every dimension `d >= 3`, the tile `{0,1}^d` has a translation set
containing the origin but missing a positive multiple of every nonzero
integer direction. A singly periodic subset containing the origin would
contain a full line, so no decomposition into singly periodic subsets
is possible.

The proof assigns cyclic colors to factorial bands, then shifts
disjoint coordinate tubes of the standard cubical tiling by one unit.
The same tile still admits a fully periodic tiling; the result is about
one translation set, not an aperiodic monotile.

| Artifact | Contents |
| --- | --- |
| [Target](TARGET.md) | Exact question, citation, date-bounded literature check and deduplication |
| [Proof](PROOF.md), [paper PDF](paper/main.pdf), [LaTeX](paper/main.tex) | Full construction for all dimensions at least three |
| [Referee audit](REVIEW.md) | Independent agent's adversarial review of the written proof |
| [Lean](lean/CubeNoWeakPeriod.lean), [build log](lean/build.log) | End-to-end formalization in dimension three, with axioms audit |
| [Python](verification/verify.py), [verification log](verification/verify.log) | Exact finite checks, including direct enumeration of candidate origins |

## Reproduce

From the repository root:
```sh
python3 verification/verify.py
./lean/build.sh
```

The Lean project pins its Lean and Mathlib versions. The script serializes
Lake builds with the shared sprint lock. First-time builders need Lean
(via Elan), Git and access to fetch the pinned dependencies. The main
declaration is `CubeNoWeakPeriod.annals_question_10_7`. The final
`#print axioms` output is restricted to `propext`, `Classical.choice`
and `Quot.sound`. The unbounded result does not rely on finite testing.

The PDF can be regenerated using two runs of `pdflatex` on
`paper/main.tex` with a standard TeX installation.
