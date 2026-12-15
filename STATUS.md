STATUS: SOLVED

**Greenfeld–Tao, Annals of Mathematics (2024), §10.5, Question 10.7:
affirmative.** The cube `{0,1}^d` has a translation set that contains
the origin but misses a positive multiple of each nonzero integer
direction, for every `d >= 3`. Thus the origin cannot belong to a
singly periodic piece of that set. The same cube has a fully periodic
tiling, so the result concerns weak periodicity of a specified tiling.

- [Target and dated literature audit](TARGET.md); no earlier resolution
  was found as of December 15, 2026. The wording was verified in the
  DOI-linked final author version; the publisher PDF was access-gated.
- [Full proof](PROOF.md) and [paper](paper/main.pdf), with both PDF pages
  rendered and inspected.
- [Independent referee audit](REVIEW.md): accepted, zero unresolved
  mathematical gaps. This was an internal audit, not journal acceptance.
- [Lean code](lean/CubeNoWeakPeriod.lean) and [build log](lean/build.log):
  full dimension-three theorem; build passed with zero errors and zero
  placeholders. The main theorem uses only `propext`, `Classical.choice`,
  and `Quot.sound`. The build used the shared sprint lock.
- [Exact Python verification](verification/verify.log): deterministic
  replay matched; 11,164 directions checked in dimensions 3–6. The
  finite checks supplement the unbounded proof.

Packaged locally. No repository creation, push, or email.
