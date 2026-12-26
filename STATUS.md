# Lean coverage of the two-thirds theorem

**Main theorem: NOT proved.** NP-completeness at k = 2n/3 is not proved in Lean. Lean proves that the reduction is correct for every formula: `Room.yes` and `Room.no` give the exact values 2t−1 and 2t, and `Room.endpoint` gives satisfiability if and only if some matching resists 2n/3 improvements. Polynomial-time bounds, hardness of the source problem and membership in NP are not covered.

Use `sh check.sh` at the package root with Lean 4.19.0 and Std. All names
below are in namespace `Room`. No native proof computation is used. Code by
dIHlHIb under MIT. Text under CC BY 4.0.

## PROVED

* **Sections 1–2.** `Formula m v` gives three signed variable indices per
  clause. A true sign is positive. Positions `z,p,x` stand for 0,1,2.
  The triangles are `C i`, `D i`, `V j`, `F i` and `S z,S p,S x` for P,Q,R.
  `census` proves there are exactly 3(2m+v+6) distinct people and lists them
  all. `strict`, `first`, `complete` prove the preference properties.
  `key` implements the stated blocks, with `code` ordering D members and
  completing the tails in one fixed permitted order.
* **Matching semantics.** `Matching` is an involution with fixed points for
  singles. `AtLeast` requires a duplicate-free list of at least the threshold
  size, each voter strictly improving. `Resists` rules this out for every
  alternative. `Can.add` joins actual matchings on disjoint sets, keeping
  the witnessed gains. No penalties are subtracted.
* **Section 3.** `cap` gives the general upper bound on this construction.
  `saturation`, `release`, `clauseNeeds`, `fanNeeds`, `save` prove the
  strict saving from a satisfying assignment by counting available helpers.
* **Section 4.** `reserve`, `takeHelper`, `five`, `six` prove the local
  guarantees. The two blocked triangles case is handled by `blocked` and
  `reroute`. The constructions select F voters. The formal counts allow
  any voter in the region, including helpers.
* **Section 5.** `privateUse`, `allStarts` give the universal lower bound.
  `bonusVariable`, `falseUse`, `unsatisfiable` give the extra gain. Repeated
  variables, repeated literals and arbitrary starting matchings are allowed.
* **Exact values and decision.** `Optimum f b` says some start rules out
  b+1 gains and every start admits at least b. `uniqueOptimum`, `yes`, `no`
  prove uniqueness and the respective values 2t−1 and 2t. `endpoint`
  proves SAT iff some start resists 2n/3 gains. Division is exact here.
  These proofs are uniform in m and v, including all m ≥ 1 of the paper.
  `positiveValue`, `oppositeValue`, `boundaryExample` instantiate the two
  repeated-literal examples at 27 and 33 people.

## PROVED in part

* **NP-completeness theorem.** `endpoint` proves the mathematical reduction
  in both directions for the specified construction and fixed tail order.

## NOT covered

* Time and encoding bounds, 3-SAT hardness, membership in NP, a general
  matching algorithm, the companion result for arbitrary profiles, or a
  theorem quantifying over every completion of the tails. The C++ checks
  and their particular tail orders are separate from the Lean proof.
