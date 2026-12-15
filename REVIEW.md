# Independent adversarial referee audit

**Verdict:** Accept the mathematical answer; zero unresolved proof gaps.
An independent assistant acting as referee reviewed the source and written
proof without editing the construction or relying on its Lean output.
The mathematical proof reviewed was `PROOF.md` at SHA-256
`e2a4168ddbd0c4bec18e0e09438d1b6f1303a6975a79470ff4a7ab2aa7f2c24a`.
This is an internal independent audit, not journal peer review.

| Objection tested | Finding |
| --- | --- |
| The source uses both dimension expressions. Does the construction only exploit notation? | No. In dimension three both coincide, and the proof works for cubic tiles in every dimension at least three. The quantifier is existence of a tiling, not the assertion that every tile admits such a translation set. |
| Could two shifts apply to one site? | A common nonzero off-axis coordinate would have two colors. Absent one, both singleton rules force a two-cycle in a cyclic order of length at least three. |
| Are tubes invariant under a one-unit move on the fine lattice, in both directions and across signed division boundaries? | Yes: coarse coordinates off the shift axis do not change and membership ignores the remaining coordinate. Each standard tile stays in a single region under coordinatewise Euclidean floor, including for negative anchors. |
| Does the map genuinely produce a level-one tiling? | Yes. It is a global bijection, with local inverse on invariant regions, and is a translation on each complete standard tile. Thus it preserves both coverage and disjointness. |
| Can the removed even anchor be reintroduced by another cube? | No. Its unique inverse under the global bijection has an odd coordinate, so is not an original anchor. |
| Do signs, axis directions or nonprimitive period vectors evade the obstruction? | No. For support of size one choose the predecessor coordinate. For size two choose an axis outside the support. For larger support any axis works. The positive multiplier puts all nonzero magnitudes in the specified band, without dividing by the direction's gcd. |
| Does finding one missing point exclude the required partition? | Yes. Any periodic piece covering the origin would contain the entire orbit of zero under a nonzero period. The proof excludes even a cover by such subsets. |
| Does the 2026 three-dimensional periodic-tiling counterexample already answer this? | Its stated and formalized result concerns finite-index invariance, not the finite union of singly periodic subsets. The constructed cube itself has a fully periodic tiling. The referee found no earlier answer in the author follow-up, the 2026 ICM lecture or the cited formalization scope. |

The referee's source cross-check is with the [authors' final version,
§10.5 and Question 10.7](https://arxiv.org/pdf/2211.15847v3#page=48).
See [TARGET.md](TARGET.md) for the publication record and access boundary.
