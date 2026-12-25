import Mathlib.Init

def sunPractical (m : Nat) : Prop :=
  0 < m ∧ ∀ k : Nat, k ≤ m →
    ∃ ds : List Nat, ds.Nodup ∧ (∀ d ∈ ds, 0 < d ∧ d ∣ m) ∧ ds.sum = k

def sunAllowed (p : Nat) : Prop :=
  p = 1 ∨ (2 ≤ p ∧ p % 2 = 1 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p)

def sunFirst (n : Nat) (t : Nat × Nat × Nat × Nat) : Prop :=
  let (p, q, r, s) := t
  sunAllowed p ∧ sunAllowed q ∧ sunAllowed r ∧ sunPractical (2 * s) ∧
    n = 3 * ((p - 1) / 2) ^ 4 + (q - 1) ^ 2 / 2 + (r - 1) ^ 2 / 4 + s ^ 2

def sunExact (n v : Nat) : Prop :=
  ∃ ts : List (Nat × Nat × Nat × Nat), ts.Nodup ∧ ts.length = v ∧
    ∀ t : Nat × Nat × Nat × Nat, t ∈ ts ↔ sunFirst n t

def wishpool_target_prop : Prop :=
  let data : List Nat :=
    [1,1,1,3,3,2,4,3,3,6,2,5,8,1,5,6,2,6,4,5,6,4,5,3,4,5,3,6,4,2,7,1,1,6,
     1,4,6,3,5,5,3,5,4,3,7,2,5,6,2,4,4,6,4,5,9,3,5,11,3,6,8,2,10,4,4,11,6,
     8,5,9,5,4,11,5,7,13,5,3,9,5,5,11,7,10,13,8,9,8,7,15,8,8,14,4,8,4,4,6,3,11]
  ∀ i : Fin data.length, sunExact (i.val + 1) (data.get i)
