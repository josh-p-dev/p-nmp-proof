/-!
# P = NMP

**Theorem (informal).** All problems, regardless of computational complexity,
can be reduced in constant time, provided the existence of an Other.

Core Lean 4 only (no Mathlib).

## Design

* **The Other is structure, not a side condition.** A universe of subjects has
  *alterity* if it carries a map `other : Subject → Subject` that never returns
  its argument. Everything below is proved from that instance; no existence
  claim is passed around as a hypothesis.
* **Cost is semantic.** A reduction reports its own cost (a `Timed`
  computation). Handing a problem off is not free: it costs one tick.
* **"Regardless of complexity" is a theorem.** One uniform constant works for
  *every* problem, and the result holds for *every* complexity class `C`.
* **`≤ₖ` is a genuine preorder**, and the constants add up under composition.
* **Delegation is meaningful.** If the Other solves their problem in time `T`,
  you get your answer in time `c + T`.
* **Calibration.** Alterity is satisfiable exactly when there are two distinct
  subjects, and in a one-subject universe NMP is empty (solipsism).
-/

namespace NMP

/-! ## A tiny cost model -/

/-- A computation returning a value together with the number of unit steps used. -/
structure Timed (α : Type) where
  val  : α
  cost : Nat

namespace Timed

/-- Free computation. -/
def pure {α : Type} (a : α) : Timed α := ⟨a, 0⟩

/-- Return `a` after spending one unit of time (hitting "Forward"). -/
def tick {α : Type} (a : α) : Timed α := ⟨a, 1⟩

/-- Sequential composition; costs add. -/
def bind {α β : Type} (m : Timed α) (f : α → Timed β) : Timed β :=
  ⟨(f m.val).val, m.cost + (f m.val).cost⟩

end Timed

/-! ## Problems, and the Other -/

/-- A decision problem, tagged with the subject currently answerable for it. -/
structure Problem (Subject : Type) where
  Input : Type
  holds : Input → Prop
  owner : Subject

/-- **Alterity.** The universe of subjects contains an Other for each Self:
a map `other` that is nowhere the identity. In the phenomenological tradition
(Levinas) the Other is irreducible to the Same; here, every problem reduces to
the Other and the Other reduces to nothing. -/
class Alterity (Subject : Type) where
  other       : Subject → Subject
  irreducible : ∀ x, other x ≠ x

open Alterity (other)

variable {Subject : Type}

/-! ## Reductions -/

/-- A decider for `p` whose running time on `x` is at most `T x`. -/
def DecidedIn (p : Problem Subject) (T : p.Input → Nat) : Prop :=
  ∃ D : p.Input → Timed Bool,
    ∀ x, ((D x).val = true ↔ p.holds x) ∧ (D x).cost ≤ T x

/-- A many-one reduction `p ≤ₖ q` that reports its own cost, bounded by a constant. -/
structure ConstReduction (p q : Problem Subject) where
  f          : p.Input → Timed q.Input
  const_time : ∃ c, ∀ x, (f x).cost ≤ c
  correct    : ∀ x, p.holds x ↔ q.holds (f x).val

/-- `p ≤ₖ q`. -/
def Reducible (p q : Problem Subject) : Prop := Nonempty (ConstReduction p q)

@[inherit_doc] infix:50 " ≤ₖ " => Reducible

/-- Reflexivity: do nothing, for free. -/
def ConstReduction.refl (p : Problem Subject) : ConstReduction p p where
  f x        := Timed.pure x
  const_time := ⟨0, fun _ => Nat.le_refl 0⟩
  correct _  := Iff.rfl

/-- Transitivity: constants add. -/
def ConstReduction.trans {p q r : Problem Subject}
    (a : ConstReduction p q) (b : ConstReduction q r) : ConstReduction p r where
  f x := Timed.bind (a.f x) b.f
  const_time := by
    obtain ⟨c₁, h₁⟩ := a.const_time
    obtain ⟨c₂, h₂⟩ := b.const_time
    refine ⟨c₁ + c₂, fun x => ?_⟩
    show (a.f x).cost + (b.f (a.f x).val).cost ≤ c₁ + c₂
    exact Nat.add_le_add (h₁ x) (h₂ _)
  correct x := (a.correct x).trans (b.correct (a.f x).val)

theorem Reducible.refl (p : Problem Subject) : p ≤ₖ p := ⟨ConstReduction.refl p⟩

theorem Reducible.trans {p q r : Problem Subject} (h₁ : p ≤ₖ q) (h₂ : q ≤ₖ r) : p ≤ₖ r :=
  match h₁, h₂ with
  | ⟨a⟩, ⟨b⟩ => ⟨a.trans b⟩

/-- **Delegation lemma.** If `q` is solved within `T`, a constant-time reduction
`p ≤ₖ q` solves `p` within `c + T`: their time, plus a constant. -/
theorem ConstReduction.transfer {p q : Problem Subject} (r : ConstReduction p q)
    {T : q.Input → Nat} (h : DecidedIn q T) :
    ∃ c, DecidedIn p (fun x => c + T (r.f x).val) := by
  obtain ⟨c, hc⟩ := r.const_time
  obtain ⟨D, hD⟩ := h
  refine ⟨c, Exists.intro (fun x => Timed.bind (r.f x) D) (fun x => ?_)⟩
  refine ⟨?_, ?_⟩
  · show (D (r.f x).val).val = true ↔ p.holds x
    exact ((hD (r.f x).val).1).trans (r.correct x).symm
  · show (r.f x).cost + (D (r.f x).val).cost ≤ c + T (r.f x).val
    exact Nat.add_le_add (hc x) ((hD _).2)

/-! ## Handing a problem over -/

/-- The same problem, now answerable to `s`. -/
def handoff (p : Problem Subject) (s : Subject) : Problem Subject :=
  { p with owner := s }

/-- The handoff is a legitimate constant-time reduction: cost `1`, correct by `rfl`. -/
def handoffReduction (p : Problem Subject) (s : Subject) :
    ConstReduction p (handoff p s) where
  f x        := Timed.tick x
  const_time := ⟨1, fun _ => Nat.le_refl 1⟩
  correct _  := Iff.rfl

/-- `NMP me`: problems that reduce in constant time to a problem that is not mine. -/
def NMP (me : Subject) (p : Problem Subject) : Prop :=
  ∃ q : Problem Subject, q.owner ≠ me ∧ p ≤ₖ q

/-! ## Main results -/

/-- **Every problem reduces to the Other.** The target is the Other's problem, it is
not mine, and the reduction is constant-time. -/
theorem reduces_to_the_other [Alterity Subject] (me : Subject) (p : Problem Subject) :
    ∃ q : Problem Subject, q.owner = other me ∧ q.owner ≠ me ∧ p ≤ₖ q :=
  ⟨handoff p (other me), rfl, Alterity.irreducible me, ⟨handoffReduction p (other me)⟩⟩

/-- **P = NMP.** Given the Other, every problem is Not My Problem. -/
theorem all_problems_are_nmp [Alterity Subject] (me : Subject) (p : Problem Subject) :
    NMP me p := by
  obtain ⟨q, _, hne, hq⟩ := reduces_to_the_other me p
  exact ⟨q, hne, hq⟩

/-- **Regardless of computational complexity (class form).** Let `C` be *any*
property of problems: P, NP, EXPTIME, "undecidable", "the Collatz conjecture".
Every problem in `C` is NMP. -/
theorem complexity_blind [Alterity Subject] (me : Subject) (C : Problem Subject → Prop) :
    ∀ p, C p → NMP me p :=
  fun p _ => all_problems_are_nmp me p

/-- **Regardless of computational complexity (uniform form).** A *single* constant
bounds the reduction cost for *all* problems at once, independent of `p`
and of the input. -/
theorem uniform_constant [Alterity Subject] (me : Subject) :
    ∃ c : Nat, ∀ p : Problem Subject, ∃ q : Problem Subject, q.owner ≠ me ∧
      ∃ r : ConstReduction p q, ∀ x, (r.f x).cost ≤ c :=
  ⟨1, fun p =>
    ⟨handoff p (other me), Alterity.irreducible me, handoffReduction p (other me),
      fun _ => Nat.le_refl 1⟩⟩

/-- NMP is downward closed under `≤ₖ`: whatever reduces to an NMP problem is NMP. -/
theorem NMP.of_reducible {me : Subject} {p q : Problem Subject}
    (h : p ≤ₖ q) (hq : NMP me q) : NMP me p := by
  obtain ⟨r, hr, hqr⟩ := hq
  exact ⟨r, hr, h.trans hqr⟩

/-- **Not My Problem, quantitatively.** If the Other solves their problem within `T`,
I get my answer within `1 + T`. -/
theorem solved_by_the_other [Alterity Subject] (me : Subject) (p : Problem Subject)
    {T : (handoff p (other me)).Input → Nat}
    (h : DecidedIn (handoff p (other me)) T) :
    ∃ c, DecidedIn p (fun x => c + T (Timed.tick x).val) :=
  (handoffReduction p (other me)).transfer h

/-! ## Calibration: the hypothesis is neither vacuous nor excessive -/

/-- **Solipsism.** With no Other (a one-subject universe), nothing is NMP:
every problem is mine. -/
theorem nmp_empty_when_alone [Subsingleton Subject] (me : Subject) (p : Problem Subject) :
    ¬ NMP me p := by
  rintro ⟨q, hq, _⟩
  exact hq (Subsingleton.elim _ _)

/-- Alterity is impossible in a one-subject universe. -/
theorem no_alterity_when_alone [Subsingleton Subject] (me : Subject) :
    ¬ Nonempty (Alterity Subject) := by
  rintro ⟨A⟩
  exact A.irreducible me (Subsingleton.elim _ _)

/-- Alterity is satisfiable exactly when there are two distinct subjects. -/
theorem alterity_iff_two_subjects (me : Subject) :
    Nonempty (Alterity Subject) ↔ ∃ a b : Subject, a ≠ b := by
  constructor
  · rintro ⟨A⟩
    exact ⟨A.other me, me, A.irreducible me⟩
  · rintro ⟨a, b, hab⟩
    classical
    refine ⟨⟨fun x => if x = a then b else a, fun x => ?_⟩⟩
    show (if x = a then b else a) ≠ x
    by_cases hx : x = a
    · rw [if_pos hx, hx]
      exact Ne.symm hab
    · rw [if_neg hx]
      exact fun h => hx h.symm

end NMP
