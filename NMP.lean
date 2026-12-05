/-!
# P = NMP

**Theorem (informal).** All problems, regardless of computational complexity,
can be reduced in constant time, provided the existence of an Other.

Core Lean 4 only (no Mathlib).

## Overview

* **Structure over side conditions.** A universe of subjects has *alterity*
  when equipped with a fixed-point-free endomorphism `other : Subject → Subject`.
  All positive results are derived from this typeclass instance.
* **Explicit cost semantics.** Computations are modeled in a cost-annotated
  writer monad `Timed`. Single-step ownership reassignment carries unit cost `1`.
* **Complexity invariance.** A single uniform constant bounds the reduction
  cost across all problems and arbitrary problem classes `C : Problem Subject → Prop`.
* **Preorder and transfer.** `≤ₖ` forms a preorder with additive cost bounds,
  and decision procedures transfer across reductions (`DecidedIn`).
* **Cardinality thresholds and recurrence.**
  * `|Subject| = 1`: `Alterity` is uninhabited and `NMP` is empty.
  * `|Subject| = 2`: `NMP` is universal, but `other` is necessarily an
    involution, forcing 2-periodic recurrence under iterated reduction.
  * `|Subject| ≥ 3`: local non-recurrence is satisfiable for a given subject.
  * Stratified universes: global non-recurrence holds for all subjects, every
    orbit is injective, and no maximal subject exists.
-/

namespace NMP

/-! ## Cost model -/

/-- A computation returning a value together with its unit step count. -/
structure Timed (α : Type) where
  val  : α
  cost : Nat

namespace Timed

/-- Zero-cost value injection. -/
def pure {α : Type} (a : α) : Timed α := ⟨a, 0⟩

/-- Unit-cost transition preserving the underlying value. -/
def tick {α : Type} (a : α) : Timed α := ⟨a, 1⟩

/-- Sequential composition with additive cost. -/
def bind {α β : Type} (m : Timed α) (f : α → Timed β) : Timed β :=
  ⟨(f m.val).val, m.cost + (f m.val).cost⟩

end Timed

/-! ## Decision problems and alterity -/

/-- A decision problem indexed by the subject assigned to it. -/
structure Problem (Subject : Type) where
  Input : Type
  holds : Input → Prop
  owner : Subject

/-- **Alterity.** A universe of subjects equipped with a fixed-point-free
endomorphism `other`. -/
class Alterity (Subject : Type) where
  other       : Subject → Subject
  irreducible : ∀ x, other x ≠ x

open Alterity (other)

variable {Subject : Type}

/-! ## Constant-time reductions -/

/-- A decider for `p` whose step count on `x` is bounded by `T x`. -/
def DecidedIn (p : Problem Subject) (T : p.Input → Nat) : Prop :=
  ∃ D : p.Input → Timed Bool,
    ∀ x, ((D x).val = true ↔ p.holds x) ∧ (D x).cost ≤ T x

/-- A many-one reduction `p ≤ₖ q` with a uniform constant cost bound. -/
structure ConstReduction (p q : Problem Subject) where
  f          : p.Input → Timed q.Input
  const_time : ∃ c, ∀ x, (f x).cost ≤ c
  correct    : ∀ x, p.holds x ↔ q.holds (f x).val

/-- Constant-time reducibility `p ≤ₖ q`. -/
def Reducible (p q : Problem Subject) : Prop := Nonempty (ConstReduction p q)

@[inherit_doc] infix:50 " ≤ₖ " => Reducible

/-- Reflexivity at cost `0`. -/
def ConstReduction.refl (p : Problem Subject) : ConstReduction p p where
  f x        := Timed.pure x
  const_time := ⟨0, fun _ => Nat.le_refl 0⟩
  correct _  := Iff.rfl

/-- Transitivity with additive constant bounds. -/
def ConstReduction.trans {p q r : Problem Subject}
    (a : ConstReduction p q) (b : ConstReduction q r) : ConstReduction p r where
  f x := Timed.bind (a.f x) b.f
  const_time :=
    let ⟨c₁, h₁⟩ := a.const_time
    let ⟨c₂, h₂⟩ := b.const_time
    ⟨c₁ + c₂, fun x => Nat.add_le_add (h₁ x) (h₂ _)⟩
  correct x := (a.correct x).trans (b.correct (a.f x).val)

theorem Reducible.refl (p : Problem Subject) : p ≤ₖ p := ⟨ConstReduction.refl p⟩

theorem Reducible.trans {p q r : Problem Subject} (h₁ : p ≤ₖ q) (h₂ : q ≤ₖ r) : p ≤ₖ r :=
  match h₁, h₂ with
  | ⟨a⟩, ⟨b⟩ => ⟨a.trans b⟩

/-- **Transfer lemma (explicit bound).** If `r` has cost at most `c` and `q` is
decided within `T`, then `p` is decided within `c + T`. -/
theorem ConstReduction.transfer_at {p q : Problem Subject} (r : ConstReduction p q)
    {c : Nat} (hc : ∀ x, (r.f x).cost ≤ c)
    {T : q.Input → Nat} (h : DecidedIn q T) :
    DecidedIn p (fun x => c + T (r.f x).val) :=
  let ⟨D, hD⟩ := h
  ⟨fun x => Timed.bind (r.f x) D, fun x =>
    ⟨((hD (r.f x).val).1).trans (r.correct x).symm,
     Nat.add_le_add (hc x) ((hD _).2)⟩⟩

/-- **Transfer lemma.** Decidability transfers backward along `ConstReduction`
with an additive constant overhead. -/
theorem ConstReduction.transfer {p q : Problem Subject} (r : ConstReduction p q)
    {T : q.Input → Nat} (h : DecidedIn q T) :
    ∃ c, DecidedIn p (fun x => c + T (r.f x).val) :=
  let ⟨c, hc⟩ := r.const_time
  ⟨c, r.transfer_at hc h⟩

/-! ## Ownership reassignment and the class NMP -/

/-- The underlying predicate of `p`, reassigned to subject `s`. -/
def reassign (p : Problem Subject) (s : Subject) : Problem Subject :=
  { p with owner := s }

/-- Reassignment is a constant-time reduction of cost `1`. -/
def reassignReduction (p : Problem Subject) (s : Subject) :
    ConstReduction p (reassign p s) where
  f x        := Timed.tick x
  const_time := ⟨1, fun _ => Nat.le_refl 1⟩
  correct _  := Iff.rfl

/-- `NMP s`: problems reducible in constant time to a problem whose owner is
distinct from `s`. -/
def NMP (s : Subject) (p : Problem Subject) : Prop :=
  ∃ q : Problem Subject, q.owner ≠ s ∧ p ≤ₖ q

/-! ## Main results -/

/-- Every problem reduces in constant time to a problem owned by `other s`. -/
theorem reduces_to_other [Alterity Subject] (s : Subject) (p : Problem Subject) :
    ∃ q : Problem Subject, q.owner = other s ∧ q.owner ≠ s ∧ p ≤ₖ q :=
  ⟨reassign p (other s), rfl, Alterity.irreducible s, ⟨reassignReduction p (other s)⟩⟩

/-- **P = NMP.** Under `Alterity`, every problem belongs to `NMP s`. -/
theorem all_problems_nmp [Alterity Subject] (s : Subject) (p : Problem Subject) :
    NMP s p :=
  let ⟨q, _, hne, hq⟩ := reduces_to_other s p
  ⟨q, hne, hq⟩

/-- **Complexity invariance (class form).** Every predicate class
`C : Problem Subject → Prop` is contained in `NMP s`. -/
theorem complexity_invariant [Alterity Subject] (s : Subject) (C : Problem Subject → Prop) :
    ∀ p, C p → NMP s p :=
  fun p _ => all_problems_nmp s p

/-- **Complexity invariance (uniform form).** A single constant bounds the
reduction cost simultaneously for all problems and all inputs. -/
theorem uniform_bound [Alterity Subject] (s : Subject) :
    ∃ c : Nat, ∀ p : Problem Subject, ∃ q : Problem Subject, q.owner ≠ s ∧
      ∃ r : ConstReduction p q, ∀ x, (r.f x).cost ≤ c :=
  ⟨1, fun p =>
    ⟨reassign p (other s), Alterity.irreducible s, reassignReduction p (other s),
      fun _ => Nat.le_refl 1⟩⟩

/-- `NMP s` is downward closed under `≤ₖ`. -/
theorem NMP.of_reducible {s : Subject} {p q : Problem Subject}
    (h : p ≤ₖ q) (hq : NMP s q) : NMP s p :=
  let ⟨r, hr, hqr⟩ := hq
  ⟨r, hr, h.trans hqr⟩

/-- Quantitative transfer: if the reassigned problem is decided within `T`,
the original problem is decided within `1 + T`. -/
theorem decided_via_other [Alterity Subject] (s : Subject) (p : Problem Subject)
    {T : (reassign p (other s)).Input → Nat}
    (h : DecidedIn (reassign p (other s)) T) :
    DecidedIn p (fun x => 1 + T x) :=
  (reassignReduction p (other s)).transfer_at (fun _ => Nat.le_refl 1) h

/-! ## Boundary calibration (cardinality 1 and 2) -/

/-- In a subsingleton universe, `NMP s` is empty. -/
theorem nmp_empty_of_subsingleton [Subsingleton Subject] (s : Subject) (p : Problem Subject) :
    ¬ NMP s p :=
  fun ⟨_, hq, _⟩ => hq (Subsingleton.elim _ _)

/-- `Alterity` is uninhabited on any subsingleton type. -/
theorem no_alterity_of_subsingleton [Subsingleton Subject] (s : Subject) :
    ¬ Nonempty (Alterity Subject) :=
  fun ⟨A⟩ => A.irreducible s (Subsingleton.elim _ _)

/-- Given two distinct elements, every `x` has some `y ≠ x`. -/
private theorem exists_ne_of_two {a b : Subject} (hab : a ≠ b) (x : Subject) :
    ∃ y : Subject, y ≠ x := by
  by_cases h : x = a
  · exact ⟨b, fun hbx => hab (h.symm.trans hbx.symm)⟩
  · exact ⟨a, fun hax => h hax.symm⟩

/-- `Alterity` is satisfiable if and only if `Subject` contains two distinct elements. -/
theorem alterity_iff_two_subjects (s : Subject) :
    Nonempty (Alterity Subject) ↔ ∃ a b : Subject, a ≠ b :=
  ⟨fun ⟨A⟩ => ⟨A.other s, s, A.irreducible s⟩,
   fun ⟨a, b, hab⟩ =>
     ⟨⟨fun x => Classical.choose (exists_ne_of_two hab x),
       fun x => Classical.choose_spec (exists_ne_of_two hab x)⟩⟩⟩

/-! ## Iterated reductions, recurrence, and stratification -/

/-- The `n`-th iterate of `other`. -/
def orbit [Alterity Subject] : Nat → Subject → Subject
  | 0, s     => s
  | n + 1, s => other (orbit n s)

/-- The `n`-fold composition of single-step reassignments along the orbit of `p.owner`. -/
def iterReduction [Alterity Subject] (p : Problem Subject) :
    (n : Nat) → ConstReduction p (reassign p (orbit n p.owner))
  | 0 => {
      f          := fun x => Timed.pure x
      const_time := ⟨0, fun _ => Nat.le_refl 0⟩
      correct    := fun _ => Iff.rfl
    }
  | n + 1 =>
      (iterReduction p n).trans
        (reassignReduction (reassign p (orbit n p.owner)) (other (orbit n p.owner)))

theorem iterReduction_cost [Alterity Subject] (p : Problem Subject) (n : Nat) (x : p.Input) :
    ((iterReduction p n).f x).cost = n := by
  induction n with
  | zero      => rfl
  | succ _ ih => exact congrArg (· + 1) ih

theorem iterReduction_val [Alterity Subject] (p : Problem Subject) (n : Nat) (x : p.Input) :
    ((iterReduction p n).f x).val = x := by
  induction n with
  | zero      => rfl
  | succ _ ih => exact ih

/-- A subject is *non-recurrent* if its positive orbit under `other` never returns to it. -/
def NonRecurrent [Alterity Subject] (s : Subject) : Prop :=
  ∀ n, orbit (n + 1) s ≠ s

/-- When `Subject` has cardinality at most `2`, `other` is necessarily an involution. -/
theorem involution_of_at_most_two [Alterity Subject]
    (h2 : ∀ a b c : Subject, a = b ∨ a = c ∨ b = c) (s : Subject) :
    other (other s) = s :=
  match h2 s (other s) (other (other s)) with
  | Or.inl h          => absurd h.symm (Alterity.irreducible s)
  | Or.inr (Or.inl h) => h.symm
  | Or.inr (Or.inr h) => absurd h.symm (Alterity.irreducible (other s))

theorem orbit_two_mul [Alterity Subject]
    (hinv : ∀ x : Subject, other (other x) = x) (s : Subject) :
    ∀ k, orbit (2 * k) s = s
  | 0     => rfl
  | k + 1 => (hinv (orbit (2 * k) s)).trans (orbit_two_mul hinv s k)

/-- **2-periodic recurrence.** When `|Subject| ≤ 2`, every problem returns to
its original owner after `2 * k` steps with input unchanged and accumulated cost `2 * k`. -/
theorem recurrence_of_at_most_two [Alterity Subject]
    (h2 : ∀ a b c : Subject, a = b ∨ a = c ∨ b = c)
    (p : Problem Subject) (k : Nat) :
    let q := reassign p (orbit (2 * k) p.owner)
    q.owner = p.owner ∧
    ∃ r : ConstReduction p q, ∀ x, (r.f x).val = x ∧ (r.f x).cost = 2 * k :=
  ⟨orbit_two_mul (involution_of_at_most_two h2) p.owner k,
   iterReduction p (2 * k),
   fun x => ⟨iterReduction_val p (2 * k) x, iterReduction_cost p (2 * k) x⟩⟩

/-- No subject is non-recurrent when `|Subject| ≤ 2`. -/
theorem not_nonRecurrent_of_at_most_two [Alterity Subject]
    (h2 : ∀ a b c : Subject, a = b ∨ a = c ∨ b = c) (s : Subject) :
    ¬ NonRecurrent s :=
  fun h => h 1 (involution_of_at_most_two h2 s)

/-- Given `a, b ≠ s` with `a ≠ b`, every `x` has some `y ≠ x` with `y ≠ s`. -/
private theorem exists_ne_ne {s a b : Subject} (has : a ≠ s) (hbs : b ≠ s) (hab : a ≠ b)
    (x : Subject) : ∃ y : Subject, y ≠ x ∧ y ≠ s := by
  by_cases h : x = a
  · exact ⟨b, fun hbx => hab (h.symm.trans hbx.symm), hbs⟩
  · exact ⟨a, fun hax => h hax.symm, has⟩

/-- Local non-recurrence at `s` is satisfiable if and only if there exist two
distinct subjects other than `s` (`|Subject| ≥ 3`). -/
theorem nonRecurrent_iff_three_subjects (s : Subject) :
    (∃ inst : Alterity Subject, @NonRecurrent Subject inst s) ↔
      ∃ a b : Subject, a ≠ s ∧ b ≠ s ∧ a ≠ b :=
  ⟨fun ⟨A, hnr⟩ =>
    ⟨A.other s, A.other (A.other s),
      A.irreducible s, hnr 1, Ne.symm (A.irreducible (A.other s))⟩,
   fun ⟨a, b, has, hbs, hab⟩ =>
     let inst : Alterity Subject :=
       { other := fun x => Classical.choose (exists_ne_ne has hbs hab x)
         irreducible := fun x => (Classical.choose_spec (exists_ne_ne has hbs hab x)).1 }
     have hne : ∀ y, inst.other y ≠ s := fun y =>
       (Classical.choose_spec (exists_ne_ne has hbs hab y)).2
     ⟨inst, fun n => hne (@orbit Subject inst n s)⟩⟩

/-- **Stratified alterity.** A universe equipped with a `Nat`-valued rank that
strictly increases under `other`. -/
class Stratified (Subject : Type) extends Alterity Subject where
  level  : Subject → Nat
  strict : ∀ x, level x < level (other x)

theorem level_lt_of_lt [Stratified Subject] (s : Subject) {m n : Nat} (h : m < n) :
    Stratified.level (orbit m s) < Stratified.level (orbit n s) := by
  induction h with
  | refl          => exact Stratified.strict (orbit m s)
  | @step k _ ih  => exact Nat.lt_trans ih (Stratified.strict (orbit k s))

/-- In a stratified universe, every subject is non-recurrent. -/
theorem global_nonRecurrent [Stratified Subject] (s : Subject) :
    NonRecurrent s := fun n h => by
  have hlt := level_lt_of_lt s (Nat.succ_le_succ (Nat.zero_le n))
  rw [h] at hlt
  exact Nat.lt_irrefl _ hlt

private theorem nat_trichotomy : ∀ m n : Nat, m < n ∨ m = n ∨ n < m
  | 0, 0         => Or.inr (Or.inl rfl)
  | 0, n + 1     => Or.inl (Nat.succ_le_succ (Nat.zero_le n))
  | m + 1, 0     => Or.inr (Or.inr (Nat.succ_le_succ (Nat.zero_le m)))
  | m + 1, n + 1 =>
      match nat_trichotomy m n with
      | Or.inl h          => Or.inl (Nat.succ_le_succ h)
      | Or.inr (Or.inl h) => Or.inr (Or.inl (congrArg Nat.succ h))
      | Or.inr (Or.inr h) => Or.inr (Or.inr (Nat.succ_le_succ h))

/-- Every orbit in a stratified universe is injective; in particular, any
inhabited stratified universe is infinite. -/
theorem orbit_injective [Stratified Subject] (s : Subject) {m n : Nat}
    (h : orbit m s = orbit n s) : m = n := by
  match nat_trichotomy m n with
  | Or.inl hlt =>
      have h' := level_lt_of_lt s hlt
      rw [h] at h'
      exact absurd h' (Nat.lt_irrefl _)
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr hgt) =>
      have h' := level_lt_of_lt s hgt
      rw [h] at h'
      exact absurd h' (Nat.lt_irrefl _)

/-- A stratified universe admits no maximal subject. -/
theorem no_maximal_subject [Stratified Subject] :
    ¬ ∃ top : Subject, ∀ x : Subject, Stratified.level x ≤ Stratified.level top := by
  intro ⟨top, hmax⟩
  have h1 : Stratified.level top < Stratified.level (other top) := Stratified.strict top
  have h2 : Stratified.level (other top) ≤ Stratified.level top := hmax (other top)
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)

/-- Stratified alterity is satisfiable (witnessed by `Nat`). -/
instance : Stratified Nat where
  other       := Nat.succ
  irreducible := fun n h => by
    have hlt := Nat.lt_succ_self n
    rw [h] at hlt
    exact Nat.lt_irrefl n hlt
  level       := id
  strict      := Nat.lt_succ_self

end NMP