# Lean proof for permutation distributions

The file [Perm.lean](Perm.lean) states both theorems of [the note](../note.pdf) and prints their axioms, which are `propext`,
`Classical.choice` and `Quot.sound`. Nothing is quoted from the literature, and `native_decide` is not used.

## The statements

**Theorem 1.1 of the note, Conjecture 3.4 of Su, Zou and Hu** ([arXiv:2505.01971v2](https://arxiv.org/abs/2505.01971v2)):

```lean
theorem conjecture_3_4_written_out (n : ℕ) (a : Fin n → ℝ) (I J K L : Finset (Fin n))
    (hIJ : Disjoint I J) (hIK : Disjoint I K) (hJK : Disjoint J K)
    (hIL : Disjoint I L) (hJL : Disjoint J L) (hKL : Disjoint K L)
    (ψ : (L → ℝ) → ℝ) (hψ : Monotone ψ) :
    AntitoneOn
      (fun x : (I → ℝ) × (J → ℝ) × (K → ℝ) =>
        ∫ σ, ψ (fun i => a (σ i)) ∂(Perm.uniformPerm n)[|{σ | (∀ i : I, x.1 i ≤ a (σ i)) ∧
          (∀ j : J, a (σ j) ≤ x.2.1 j) ∧ ∀ k : K, a (σ k) = x.2.2 k}])
      {x | 0 < Perm.uniformPerm n {σ | (∀ i : I, x.1 i ≤ a (σ i)) ∧
          (∀ j : J, a (σ j) ≤ x.2.1 j) ∧ ∀ k : K, a (σ k) = x.2.2 k}}
```

The one definition that is not Mathlib's own, from `Perm/Probability.lean`:

```lean
/-- The uniform probability measure on the `n!` permutations of the indices. -/
noncomputable def uniformPerm (n : ℕ) : Measure (Equiv.Perm (Fin n)) := uniformOn Set.univ
```

Every set of permutations is measurable (the instance above it in the same file). So `σ` is a uniformly random permutation of the indices
0, ..., n-1, and `X_i = a (σ i)`. The notation `P[|E]` is Mathlib's conditional measure given `E`, and `∫` is the integral, here a finite sum.
`AntitoneOn g S` says that `g y ≤ g x` for all `x ≤ y` in `S`. The order on the triples `(x_I, x_J, x_K)` is the coordinatewise one, so
this contains the case in which only one threshold moves. `S` is the set of thresholds for which the condition has positive probability.

**Theorem 1.2 of the note, for intervals.** With numbers of permutations and up-sets:

```lean
theorem interval_theorem_written_out (n : ℕ) (a : Fin n → ℝ) (P L : Finset (Fin n))
    (hPL : Disjoint P L) (l l' : Fin n → WithBot ℝ) (u u' : Fin n → WithTop ℝ)
    (hl : ∀ p ∈ P, l p ≤ l' p) (hu : ∀ p ∈ P, u p ≤ u' p)
    (U : Set (L → ℝ)) (hU : IsUpperSet U) :
    #{σ : Equiv.Perm (Fin n) | (∀ p ∈ P, l' p ≤ (a (σ p) : WithBot ℝ) ∧ (a (σ p) : WithTop ℝ) ≤ u' p) ∧
        (fun i : L => a (σ i)) ∈ U} *
      #{σ : Equiv.Perm (Fin n) | ∀ p ∈ P, l p ≤ (a (σ p) : WithBot ℝ) ∧ (a (σ p) : WithTop ℝ) ≤ u p} ≤
    #{σ : Equiv.Perm (Fin n) | (∀ p ∈ P, l p ≤ (a (σ p) : WithBot ℝ) ∧ (a (σ p) : WithTop ℝ) ≤ u p) ∧
        (fun i : L => a (σ i)) ∈ U} *
      #{σ : Equiv.Perm (Fin n) | ∀ p ∈ P, l' p ≤ (a (σ p) : WithBot ℝ) ∧ (a (σ p) : WithTop ℝ) ≤ u' p}
```

`WithBot ℝ` and `WithTop ℝ` are the reals with -∞ and with +∞. If both conditions are possible, division by the two numbers of
permutations gives the inequality between conditional probabilities. The same theorem for conditional means of an increasing function is
`Perm.interval_condMean`, with the definitions of `Perm/Defs.lean`:

```lean
/-- The random vector: `X a σ i` is the value at position `i` when the permutation is `σ`. -/
def X (a : Fin n → α) (σ : Equiv.Perm (Fin n)) : Fin n → α := fun i => a (σ i)

def XOn (a : Fin n → α) (L : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : L → α :=
  fun i => X a σ i

def intervalEvent [LinearOrder α] (a : Fin n → α) (P : Finset (Fin n))
    (l : Fin n → WithBot α) (u : Fin n → WithTop α) : Finset (Equiv.Perm (Fin n)) :=
  {σ | ∀ p ∈ P, l p ≤ ((X a σ p : α) : WithBot α) ∧ ((X a σ p : α) : WithTop α) ≤ u p}

noncomputable def condMean (E : Finset (Equiv.Perm (Fin n))) (g : Equiv.Perm (Fin n) → ℝ) : ℝ :=
  (∑ σ ∈ E, g σ) / (#E : ℝ)
```

To check the statements, read `Perm.lean` and the definitions above. Everything else is checked by Lean.

## Build

The folder contains all files that are needed except Mathlib. With [elan](https://github.com/leanprover/elan) installed, in this folder:

```bash
lake exe cache get
```

```bash
lake build
```

The first command downloads the compiled Mathlib library. The second compiles 11 files; this takes less than a minute on a laptop. It was
run in a copy of this folder, offline, with Mathlib v4.36.0 already installed; `lake exe cache get` was not run. The warnings that recommend
the keyword `module` are harmless. At the end `lake build` prints the axioms.

## Contents

| File | Content | In the note |
|---|---|---|
| `Perm.lean` | the theorems written out, the axioms | Theorems 1.1 and 1.2 |
| `Perm/Algebra` | inequalities between real numbers | Lemma 2.1, end of Section 3 |
| `Perm/Glue` | sums over bijections; removal of one position and one label | equation (2.1) |
| `Perm/Weight` | the weight "all conditions hold, then `f`" | notation of Section 2 |
| `Perm/Raise` | raising one number, by induction on the number of conditions | Lemma 2.2 |
| `Perm/Shift` | moving the allowed sets, one position at a time and along a path | Section 3 |
| `Perm/Defs` | definitions near to the source, with examples that Lean evaluates | Section 1 |
| `Perm/Statement` | the two statements as propositions | Theorems 1.1 and 1.2 |
| `Perm/Means` | from weighted sums to conditional means | proof of Theorem 1.2 |
| `Perm/Main` | the theorems with counts and averages | Theorems 1.1 and 1.2 |
| `Perm/Probability` | Theorem 1.1 with Mathlib's conditional measure and integral | Theorem 1.1 |

The central part (`Raise`, `Shift`) allows arbitrary sets that contain with two points all points between them, and values in any linearly ordered
set. The inequality of Lemma 2.1 is proved by another computation than in the note.

The files were written by agents running Anthropic's Claude Opus 5.6.
