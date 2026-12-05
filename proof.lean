/-!
# The NMP Reduction

"All problems regardless of complexity can be reduced to somebody else's problem in constant time. Provided someone else exists."

Core Lean 4 only, no Mathlib.
-/

/-- A decision problem, tagged with an owner and a complexity score. -/
structure Problem (Person : Type) where
  Input      : Type
  holds      : Input → Prop
  owner      : Person
  complexity : Nat

/-- A many-one reduction `p ≤ q` whose cost is bounded by a single constant. -/
structure ConstReduction {Person : Type} (p q : Problem Person) where
  f          : p.Input → q.Input
  cost       : p.Input → Nat
  const_time : ∃ c, ∀ x, cost x ≤ c
  correct    : ∀ x, p.holds x ↔ q.holds (f x)

/-- **NMP.** Given at least one other person besides `me`, every problem of
complexity at least `n` reduces in constant time to a problem that is not mine. -/
theorem sufficiently_complicated_is_nmp
    {Person : Type} (me : Person) (somebody : ∃ s : Person, s ≠ me)
    (p : Problem Person) (n : Nat) (_hard : n ≤ p.complexity) :
    ∃ q : Problem Person, q.owner ≠ me ∧ Nonempty (ConstReduction p q) := by
  obtain ⟨other, hother⟩ := somebody
  refine ⟨{ p with owner := other }, hother, ⟨?_⟩⟩
  exact
    { f := id
      cost := fun _ => 0
      const_time := ⟨0, fun _ => Nat.le_refl 0⟩
      correct := fun _ => Iff.rfl }
