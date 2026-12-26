# Roommate matchings at the exact two-thirds threshold

Research draft by **dIHlHIb**, 24 December 2026. [Paper](paper.pdf) · [LaTeX source](paper.tex) · [Exact checks](check.cpp)

**Lean status.** NP-completeness itself is **not** proved in Lean. Lean proves the correctness of the reduction for every formula: the exact values 2t−1 and 2t, and satisfiability if and only if some matching resists 2n/3 improvements. Polynomial-time bounds, the hardness of the source problem and membership in NP are not formalized. See [Lean proof of the reduction](#lean-proof-of-the-reduction).

## Prior work

[Aziz, Csáji and Cseh (2025)](https://doi.org/10.1145/3708507) call a matching *k-stable* if no other matching strictly improves the assignments of at least k people. This generalizes Ashutosh Thakur’s majority stability, where a challenge succeeds only if more than half gain. In the [journal article](https://cgi.cse.unsw.edu.au/~haziz/kstable.pdf), Table 3 lists NP-completeness for roommates through k = 2n/3. Theorem 6.4(3) proves hardness for fixed fractions strictly below 2/3. In [Section 7](https://cgi.cse.unsw.edu.au/~haziz/kstable.pdf#page=22) they conjecture polynomial solvability for 2/3 ≤ c < 5/6, where k = cn.

The companion paper by dIHlHIb, *A sharp two-thirds bound for k-stable roommate matchings* (2026), proves that the number who can improve together can always be held to at most floor(2n/3). That leaves the decision at equality.

## Result

Can a matching keep **every** alternative below 2n/3 strict improvements? This is NP-complete even when every person ranks everyone else strictly and the first-choice arrows partition the population into directed triangles. A polynomial algorithm at this endpoint would imply P = NP.

All acceptable partners rank above staying single. Either matching may leave people single. A loss never cancels somebody else's gain. Write b for the minimum, over starting matchings, of the largest number of people who can improve in one alternative.

A formula with m three-literal clauses and v variables gives t = 2m + v + 6 triangles and n = 3t people. On these outputs b is exactly 2t−1 for satisfiable formulas and 2t for unsatisfiable formulas. The paper proves this without computation or the companion theorem.

## Lean proof of the reduction

Lean proves the reduction correct but not the NP-completeness theorem itself. With Lean 4.19.0 and Std, run `sh check.sh`. For arbitrary formulas with three literals per clause, `Room.endpoint` proves the equivalence with satisfiability and `Room.yes` and `Room.no` prove both exact optimum values. Lean uses one fixed strict completion of the preference tails, allows singles in both matchings and counts equality as a successful challenge. The complexity bounds and membership in NP remain outside Lean. See [coverage](STATUS.md).

## Reproduce the checks

From this directory run one command with a recent GCC or Clang C++17 compiler in a POSIX shell. No external libraries or downloads are needed. The checks take seconds on a recent laptop.

```sh
c++ -std=c++17 -O2 check.cpp -o check && ./check
```

The program compares the challenge search with direct enumeration of both matchings for 2,700 starts on groups of 3, 6 and 9 people. It then builds complete profiles and certifies these whole-instance optima. Each tuple stands for a disjunction, with negative integers denoting negation.

| Test | Clauses | n | Satisfiable | b |
|---|---|---:|:---:|---:|
| positive | (1,1,1) | 27 | yes | 17 |
| opposite | (1,1,1) and (−1,−1,−1) | 33 | no | 22 |
| same size | (−1,−1,−1) and (−1,1,1) | 33 | yes | 21 |
| reverse | (−1,−1,−1) and (1,1,1), reversed order within each tail group | 33 | no | 22 |
| distinct | (−1,2,3) | 33 | yes | 21 |

The last line should read `All checks passed.`

### Why the two bounds certify b

- **Upper bound.** Try starting matchings indexed by variable choices and designated clause positions, without testing the literals. Compute their best challenges directly from ranks. At a vertex with an improvement, branch over all incident positive-weight edges or leave it single. A zero-weight edge can always be omitted.
- **Lower bound.** Partition into A (the three F triangles and P,Q) and B (everyone else). Enumerate the internal part of the starting matching in each block. Give any single or externally matched person their best outsider, even if used repeatedly. An internal pair dominated for both endpoints by these outside options can be skipped. In unfinished branches, optimistically give each unassigned person the best remaining option. A challenge that succeeds against these improved assignments works throughout the branch.
- **Combining challenges.** Compute a uniform guarantee in A both alone and with any one extra D vertex available as a partner, counting only A voters. The search finds 9 and 10. A commonly worst extra vertex suffices when one exists. For each projected start in B, try a challenge inside B plus the first guarantee, or a challenge leaving some D vertex free plus the second guarantee. The same vertex is then available to A. These alternatives give a valid lower bound even if more complicated cross-block challenges exist.
- **Acceptance.** The program requires both bounds to coincide. It then compares that certified value with a separate truth-table evaluation and the proposed formula for b.

## Limits

The reduction uses n divisible by three. Its two exact values concern the constructed instances. The finite checks use small fixed inputs, exponential search and 64-bit vertex sets. They provide no general algorithm. Only the correctness of the reduction is formally verified. Its complexity bounds and membership in NP have no formal verification. A December 2026 literature search found no earlier proof at equality and cannot establish priority.

The proofs, programs and text were produced with heavy use of AI systems. One independent AI reviewer re-derived the proof and wrote the accompanying checker. No human expert or journal has reviewed this work.

## License

The code is under MIT and the text is under CC BY 4.0. See [LICENSE](LICENSE).
