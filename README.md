# Classic Finite and Graphon Cases of Sidorenko's Conjecture in Lean 4

Standalone Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of seven foundational proved cases of Sidorenko's conjecture (Sidorenko 1993; Blakley–Roy 1965), matching `google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/SidorenkoConjecture.lean`) verbatim:

### Finite-Graph Cases
- `SidorenkoConjecture.sidorenko_conjecture.variants.complete_bipartite` ($K_{s,t}$)
- `SidorenkoConjecture.sidorenko_conjecture.variants.even_cycle` ($C_{2k}$, $k \ge 2$)
- `SidorenkoConjecture.sidorenko_tree` (all finite trees)
- `SidorenkoConjecture.sidorenko_conjecture.variants.path_blakley_roy` (all paths $P_n$, Blakley–Roy 1965)

### Graphon Cases
- `SidorenkoConjecture.sidorenko_completeBipartiteGraph_graphon` ($K_{A,B}$ in graphons)
- `SidorenkoConjecture.sidorenko_even_cycle_graphon` (`SimpleGraph.cycleGraph (2 * k)` for $k \ge 1$ in graphons: the even cycle $C_{2k}$ for $k \ge 2$, and the one-edge simple graph $K_2$ at $k = 1$, where the statement is the edge-density identity)
- `SidorenkoConjecture.sidorenko_tree_graphon` (all finite trees in graphons)

All seven theorems compile without `sorry`, `native_decide`, or custom axioms (`[propext, Classical.choice, Quot.sound]` only) and pass `leanchecker` and Palomar Comparator.
