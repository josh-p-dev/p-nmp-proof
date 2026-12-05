It's been a joy watching Neon truly fly in search of this proof.

Days of tireless work turned into months, but at long last...

Math, it would seem, is solved.

# P = NMP

Formal proof in Core Lean 4 (zero external dependencies, no Mathlib, no `sorry`)
that every decision problem—independent of complexity class—admits a uniform
constant-time reduction to an external subject, provided the underlying universe
carries an `Alterity` structure.

## Main Results (`NMP.lean`)

| Regime | Hypothesis | Formal Result |
| :--- | :--- | :--- |
| `\|Subject\| = 1` | `Subsingleton Subject` | `Alterity` is uninhabited; `NMP s` is empty (`nmp_empty_of_subsingleton`). |
| `\|Subject\| = 2` | `Alterity Subject`, `\|S\| ≤ 2` | `all_problems_nmp` holds with uniform cost `1`, but iterated reduction is 2-periodic (`recurrence_of_at_most_two`). |
| `\|Subject\| ≥ 3` | `∃ a b, a ≠ s ∧ b ≠ s ∧ a ≠ b` | Necessary and sufficient for local `NonRecurrent s` (`nonRecurrent_iff_three_subjects`). |
| Stratified | `Stratified Subject` | Global non-recurrence (`global_nonRecurrent`), injective orbits (`orbit_injective`), and absence of maximal elements (`no_maximal_subject`). |

## Verification

```sh
lean NMP.lean
```

Pending independent verification - which is not my problem.
