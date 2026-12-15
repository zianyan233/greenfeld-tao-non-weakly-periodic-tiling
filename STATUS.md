# Scope of the result

The construction answers [Greenfeld–Tao, Question 10.7](TARGET.md) affirmatively
in dimension three, where both lattice expressions in the question agree.
[The paper](paper/main.pdf) also treats the natural extension to all dimensions at least three.

- [Proof checks](REVIEW.md) cover the tube disjointness, bijection, and obstruction to a singly periodic cover.
- [Lean source](lean/CubeNoWeakPeriod.lean) states the full dimension-three existence theorem.
  This release targets Lean and Mathlib 4.33.1, replacing the earlier 4.36.0-specific project
  pin and using the basic integer import. It also uses `dif_pos` and `dif_neg` for
  dependent conditionals. The construction and theorem statements are unchanged.
  [Six probes](lean/Probe.lean) expose the axiom dependencies.
- [Exact Python replay](verification/verify.log) checks 1,176 factorial boundaries and
  11,164 directions across dimensions 3–6. It does not replace the proof.

AI-assisted independent preprint. No external peer review or journal acceptance is implied.
