import Solution.PoseidonBN254GF2.Builder

/-! Meaning of a wire during construction. A wire denotes a stable bit when it
keeps that value after later product witnesses have been appended. -/

namespace Solution.PoseidonBN254GF2.Builder
open Compiler

private def bit (b : Bool) : K := if b then 1 else 0

variable {α β : Type}

abbrev Rows := Array (Gate K)

def values (xs : Array K) (rows : Rows) := execute rows.toList xs

private theorem execute_append (a b : List (Gate K)) (xs : Array K) :
    execute (a ++ b) xs = execute b (execute a xs) := by
  induction a generalizing xs with
  | nil => rfl
  | cons g a ih => exact ih _

private theorem execute_size (rows : List (Gate K)) (xs : Array K) :
    (execute rows xs).size = xs.size + rows.length := by
  induction rows generalizing xs with
  | nil => simp [execute]
  | cons g rows ih => simp only [execute, ih, Array.size_push, List.length_cons]; omega

private theorem values_push (xs : Array K) (s : Rows) (a b : W) :
    values xs (s.push (a,b)) = (values xs s).push (a.value (values xs s) * b.value (values xs s)) := by
  simp [values, execute_append, execute]

/-- The denotation also holds under every extension of the current witness array. -/
def Represents (ws : Array K) (w : W) (b : Bool) : Prop :=
  ∀ more : Array K, w.value (ws ++ more) = bit b

theorem Represents.now {ws : Array K} {w : W} {b : Bool} (h : Represents ws w b) :
    w.value ws = bit b := by simpa using h #[]

theorem Represents.extend {ws : Array K} {w : W} {b : Bool}
    (h : Represents ws w b) (more : Array K) : Represents (ws ++ more) w b :=
  fun tail => by simpa only [Array.append_assoc] using h (more ++ tail)

theorem represents_const (xs : Array K) (s : Rows) (b : Bool) :
    Represents (values xs s) ((gates xs.size).const b) b := fun _ => rfl

theorem represents_xor (xs : Array K) (s : Rows) (a b : W) (u v : Bool)
    (ha : Represents (values xs s) a u) (hb : Represents (values xs s) b v) :
    let (out, s') := ((gates xs.size).xor a b).run s
    Represents (values xs s') out (u ^^ v) := by
  intro more
  change a.value _ + b.value _ = _
  rw [ha more, hb more]
  cases u <;> cases v <;> decide

theorem represents_and (xs : Array K) (s : Rows) (a b : W) (u v : Bool)
    (ha : Represents (values xs s) a u) (hb : Represents (values xs s) b v) :
    let (out, s') := ((gates xs.size).andGate a b).run s
    Represents (values xs s') out (u && v) := by
  intro more
  change (((values xs (s.push (a,b))) ++ more)[xs.size + s.size]?).getD 0 = _
  rw [values_push, ha.now, hb.now]
  have hs : (values xs s).size = xs.size + s.size := by simp [values, execute_size]
  rw [← hs]
  simp only [Array.getElem?_append, Array.size_push, Nat.lt_succ_self, ↓reduceIte,
    Array.getElem?_push_size, Option.getD_some]
  cases u <;> cases v <;> decide

/-- Postcondition on a builder action, including preservation of all earlier wires. -/
structure Ensures {α : Type} (xs : Array K) (s : Rows) (act : M α)
    (post : Array K → α → Prop) : Prop where
  grows : ∃ more, values xs (act.run s).2 = values xs s ++ more
  holds : post (values xs (act.run s).2) (act.run s).1

theorem Ensures.pure {xs : Array K} {s : Rows} {a : α} {p : Array K → α → Prop}
    (h : p (values xs s) a) : Ensures xs s (pure a) p :=
  ⟨⟨#[], by rw [Array.append_empty]; rfl⟩, h⟩

theorem Ensures.bind {xs : Array K} {s : Rows} {act : M α} {f : α → M β}
    {p : Array K → α → Prop} {q : Array K → β → Prop}
    (h : Ensures xs s act p)
    (step : Ensures xs (act.run s).2 (f (act.run s).1) q) :
    Ensures xs s (act >>= f) q := by
  obtain ⟨a, ha⟩ := h.grows
  obtain ⟨b, hb⟩ := step.grows
  exact ⟨⟨a ++ b, by rw [← Array.append_assoc, ← ha, ← hb]; rfl⟩, step.holds⟩

theorem Ensures.weaken {xs : Array K} {s : Rows} {act : M α}
    {p q : Array K → α → Prop} (h : Ensures xs s act p)
    (hpq : ∀ ws a, p ws a → q ws a) : Ensures xs s act q :=
  ⟨h.grows, hpq _ _ h.holds⟩

theorem Ensures.keep {xs : Array K} {s : Rows} {act : M α}
    {p : Array K → α → Prop} (h : Ensures xs s act p)
    {w : W} {b : Bool} (hw : Represents (values xs s) w b) :
    Represents (values xs (act.run s).2) w b := by
  obtain ⟨extra, he⟩ := h.grows
  rw [he]
  exact hw.extend _

theorem xor_rule {xs : Array K} {s : Rows} {a b : W} {u v : Bool}
    (ha : Represents (values xs s) a u) (hb : Represents (values xs s) b v) :
    Ensures xs s ((gates xs.size).xor a b) (fun ws w => Represents ws w (u ^^ v)) :=
  ⟨⟨#[], by rw [Array.append_empty]; rfl⟩, represents_xor _ _ _ _ _ _ ha hb⟩

theorem and_rule {xs : Array K} {s : Rows} {a b : W} {u v : Bool}
    (ha : Represents (values xs s) a u) (hb : Represents (values xs s) b v) :
    Ensures xs s ((gates xs.size).andGate a b) (fun ws w => Represents ws w (u && v)) := by
  constructor
  · refine ⟨#[a.value (values xs s) * b.value (values xs s)], ?_⟩
    change values xs (s.push (a,b)) = _
    rw [values_push]
    simp
  · exact represents_and _ _ _ _ _ _ ha hb

end Solution.PoseidonBN254GF2.Builder

namespace Solution.PoseidonBN254GF2.Builder

/-- A stage names the existing input and witness values in execution order. -/
def Later (old new : Array K) : Prop := ∃ more, new = old ++ more

theorem Later.refl (s : Array K) : Later s s := ⟨#[], by simp⟩
theorem Later.trans {a b c : Array K} (h : Later a b) (h' : Later b c) : Later a c := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨y, rfl⟩ := h'
  exact ⟨x ++ y, Array.append_assoc ..⟩

variable {α β : Type}

def Runs (xs stage : Array K) (act : M α) (q : Array K → α → Prop) : Prop :=
  ∀ s, Later stage (values xs s) → Ensures xs s act q

theorem Runs.bind {xs stage : Array K} {a : M α} {f : α → M β}
    {p : Array K → α → Prop} {q : Array K → β → Prop} (ha : Runs xs stage a p)
    (hf : ∀ ws v, Later stage ws → p ws v → Runs xs ws (f v) q) :
    Runs xs stage (a >>= f) q := by
  intro s hs
  have ha' := ha s hs
  exact ha'.bind (hf _ _ (hs.trans ha'.grows) ha'.holds _ (Later.refl _))

theorem Runs.pure {xs stage : Array K} {a : α} {q : Array K → α → Prop}
    (h : ∀ ws, Later stage ws → q ws a) : Runs xs stage (pure a) q :=
  fun _ hs => Ensures.pure (h _ hs)

theorem Represents.later {old new : Array K} {w : W} {b : Bool} (h : Represents old w b)
    (e : Later old new) : Represents new w b := by
  obtain ⟨_, rfl⟩ := e
  exact h.extend _

abbrev BitPost (b : Bool) (ws : Array K) (w : W) := Represents ws w b

theorem runXor {xs stage : Array K} {a b : W} {u v : Bool}
    (ha : Represents stage a u) (hb : Represents stage b v) :
    Runs xs stage ((gates xs.size).xor a b) (BitPost (u ^^ v)) :=
  fun _ hs => xor_rule (ha.later hs) (hb.later hs)

theorem runAnd {xs stage : Array K} {a b : W} {u v : Bool}
    (ha : Represents stage a u) (hb : Represents stage b v) :
    Runs xs stage ((gates xs.size).andGate a b) (BitPost (u && v)) :=
  fun _ hs => and_rule (ha.later hs) (hb.later hs)

theorem runMux {xs ws : Array K} {s a b : W} {sel x y : Bool}
    (hs : Represents ws s sel) (ha : Represents ws a x) (hb : Represents ws b y) :
    Runs xs ws (Binary.mux (gates xs.size) s a b)
      (BitPost ((Binary.mux Binary.boolGates sel x y).run)) := by
  unfold Binary.mux
  apply Runs.bind (runXor ha hb)
  intro t d hwd hd
  apply Runs.bind (runAnd (hs.later hwd) hd)
  intro t' p hwt hp
  exact runXor (ha.later (hwd.trans hwt)) hp

end Solution.PoseidonBN254GF2.Builder
