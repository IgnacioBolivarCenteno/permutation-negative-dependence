# Negative dependence in a permutation distribution under mixed conditions

Let X = (X_1, ..., X_n) be a uniformly random arrangement of n given real numbers, repeats allowed.

**Theorem 1 (Conjecture 3.4 of Su, Zou and Hu).** Let I, J, K, L be disjoint sets of positions and let ψ be an increasing
function. Then

```math
\mathbb E\bigl[\psi(X_L)\,\bigm|\,X_I\ge x_I,\ X_J\le x_J,\ X_K=x_K\bigr]
```

is decreasing in the thresholds x_I, x_J and x_K, over all thresholds for which the condition has positive probability.

**Theorem 2 (intervals).** Let P and L be disjoint sets of positions. If for every p in P the value X_p is required to lie in a
closed interval (infinite ends allowed), and the ends of these intervals are moved up, then X_L goes down in the usual
stochastic order, provided that both conditions have positive probability.

Theorem 1 is a special case of Theorem 2. The question is from Y. Su, Z. Zou and T. Hu, *Negative dependence in knockout
tournaments*, [arXiv:2505.01971v2](https://arxiv.org/abs/2505.01971v2). They proved the cases with only one of the three kinds of
condition (their Lemma 3.3). The interval form is ours and not part of the conjecture.

In words: deal n numbered cards to n people. If what we know about the cards of some people ("at least 5", "at most 3", "exactly
4") is changed to larger numbers, then the cards of the others tend to be smaller.

## Status (2026-12-26)

| | |
|---|---|
| Original question | Conjecture 3.4 of the arXiv version (v2, 2025-08-10), Conjecture 1 of the journal version (J. Appl. Probab. 63 (2026) 536-551, [doi 10.1017/jpr.2025.10043](https://doi.org/10.1017/jpr.2025.10043)): proved, as printed there |
| Proof | Written, complete: [note.pdf](note.pdf), source [note.tex](note.tex), 6 pages. Archived at [doi:10.5281/zenodo.25663737](https://doi.org/10.5281/zenodo.25663737). Theorems 1 and 2 have the numbers 1.1 and 1.2 there |
| Depends on | Nothing outside the note |
| Not proved | When the inequality is strict; a lower bound for the difference; other distributions. Theorem 2 fails for sets that are not intervals (example in the note) |
| Lean | Complete: both theorems, in [lean](lean/), with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. It follows the proof in the note, except for the computation in Lemma 2.1 |
| Review | No human expert has refereed the proof or the note. An AI agent (Claude) that had not found the proof or written the note derived every step again, tested the lemmas and Theorem 2 with a program of its own, and compared the statements with Conjecture 3.4 and with the Lean files. Another such agent checked line by line a longer proof with the same induction. Neither found an error |
| Earlier sources | We did not find an earlier answer (search of 2026-12-26). The case of one known value at a single position is due to Block, Savits and Shaked (1985), as quoted by Hu and Yang, Statist. Probab. Lett. 66 (2004) 369-381, who extend it to random permutations of independent random variables. For the numbers of balls in urns, which is a different model, the corresponding statements are known: Hu and Xie ([J. Multivariate Anal. 97 (2006) 1342-1354](https://doi.org/10.1016/j.jmva.2005.09.008), Theorem 2.2) for the same three kinds of conditions together, and for the ends of intervals Kahn and Neiman ([arXiv 1001.0610](https://arxiv.org/abs/1001.0610), Theorem 14) and Li ([hexagonmath 2612.05125](https://hexagonmath.org/2612.05125), Lemma 3) |
| Could not be read | W. Zhuang, Y. Su, T. Hu, *Generating negative regression dependence via conditioning operations*, Statist. Probab. Lett. 231 (2026) 110623, [doi 10.1016/j.spl.2025.110623](https://doi.org/10.1016/j.spl.2025.110623): only the abstract was read; it concerns vectors conditioned on the sum of their components. Three older papers on negative dependence (Block, Bueno, Savits, Shaked 1987; Joag-Dev 1990; Hu, Hu 1999): at most the abstracts were read |

## Idea of the proof

1. **Raise one number.** If one of the n numbers is made larger and the conditions stay the same, then the values at the free positions
   go up. This is proved by induction on the number of conditions. Look at the position that receives the raised number. There are
   positions that accept it only after it was raised, and positions that accept it only before. In both cases one condition
   can be removed, and the induction hypothesis applies. An elementary inequality for weighted means combines the two cases.
2. **Raise a known value.** If X_p is known and made larger, then a smaller number is left for the others, so by step 1 their values go
   down.
3. **Move the intervals.** If one interval moves up, then low values of X_p are removed or high values are added. By step 2
   both lower the other values. The upper ends are moved before the lower ends; then no condition on the way has probability 0.

For conditions "at least" only, step 1 is in the proof of Lemma 3.3 of the source, with the same induction, and steps 2 and 3 are done there in a similar way.

## Check it yourself

The programs need Python 3.9 or later (tested with 3.12) and no packages:

```bash
python3 checks/run_all.py
```

The last line should be `ALL CHECKS PASSED`; the run takes one to two minutes and less than 1 GB of memory.

| Program | What it does |
|---|---|
| `examples.py` | computes the numbers in the examples of the note |
| `proof_steps.py` | tests the equations and inequalities of the proof on random lists of at most six numbers |
| `statement.py` | tests both theorems from the definition, by listing all permutations: Theorem 1 for n = 3, 4 with one or two positions in L and n = 5 with one, Theorem 2 for n = 3, 4; all patterns of repeated numbers, all thresholds, all up-sets |

All arithmetic is exact. The last two programs contain controls, changed statements that have to fail. The proof does not depend on
the programs, and neither does the Lean proof; how to build it is described in [lean/README.md](lean/README.md).

## Credit and use of AI

The question, the cases with one kind of condition and the induction of step 1 for conditions "at least" are due to Su, Zou and Hu. That
permutation distributions are negatively associated is due to Joag-Dev and Proschan,
[Ann. Statist. 11 (1983) 286-295](https://doi.org/10.1214/aos/1176346079). The full list of sources is in the note.

The proofs, the programs, the Lean files and the text were produced with Anthropic's Claude Opus 5.6, directed by Ignacio Bolívar
Centeno. They were checked by separate AI agents and by Lean, as the table says.

If you find an error or an earlier source, please open an issue.

## Licence

Text: [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Programs and Lean code: [Apache 2.0](LICENSE-APACHE-2.0.txt).
