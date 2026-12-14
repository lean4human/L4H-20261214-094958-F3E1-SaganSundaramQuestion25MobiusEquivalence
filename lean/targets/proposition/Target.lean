import Mathlib

open scoped BigOperators

/-- The proper cumulative unions of an ordered divisible partition form a chain. -/
def saganSundaramQ25IsCutChain {n : ℕ} (d : ℕ)
    (cuts : Finset (Finset (Fin n))) : Prop :=
  (∀ c ∈ cuts, 0 < c.card ∧ c.card < n ∧ d ∣ c.card) ∧
    ∀ c ∈ cuts, ∀ e ∈ cuts, c ⊆ e ∨ e ⊆ c

/-- At positive sizes, the fresh-bottom Möbius number is the sum of
the negatives of the Boolean upper-interval Möbius values.
There is one more block than there are proper cuts. -/
noncomputable def saganSundaramQ25OrderedNumber (d m : ℕ) : ℤ := by
  classical
  let n := d * m
  exact if n = 0 then 1 else
    ∑ cuts ∈ (Finset.univ : Finset (Finset (Finset (Fin n)))).filter
      (saganSundaramQ25IsCutChain d), (-1 : ℤ) ^ (cuts.card + 1)

/-- An unordered divisible partition is a family of nonempty, disjoint blocks
of size divisible by d whose union is the ground set. -/
def saganSundaramQ25IsPartition {n : ℕ} (d : ℕ)
    (blocks : Finset (Finset (Fin n))) : Prop :=
  (∀ b ∈ blocks, 0 < b.card ∧ d ∣ b.card) ∧
    (∀ b ∈ blocks, ∀ c ∈ blocks, b ≠ c → Disjoint b c) ∧
    ∀ x : Fin n, ∃ b ∈ blocks, x ∈ b

/-- At positive sizes, the fresh-bottom Möbius number is the sum of the
negatives of the ordinary partition-lattice Möbius values on the blocks. -/
noncomputable def saganSundaramQ25UnorderedNumber (d m : ℕ) : ℤ := by
  classical
  exact ∑ blocks ∈ (Finset.univ : Finset (Finset (Finset (Fin (d * m))))).filter
    (saganSundaramQ25IsPartition d),
    (-1 : ℤ) ^ blocks.card * (Nat.factorial (blocks.card - 1) : ℤ)

/-- A descent at position i compares the entries at zero-based indices i-1 and i. -/
def saganSundaramQ25Descents {n : ℕ} (π : Equiv.Perm (Fin n)) : Set ℕ :=
  {i | ∃ a b : Fin n, a.val + 1 = i ∧ b.val = i ∧ π b < π a}

/-- These positions are prescribed independently of the length of the permutation. -/
def saganSundaramQ25RequiredDescents (d m : ℕ) : Set ℕ :=
  {i | ∃ j : ℕ, 0 < j ∧ j < m ∧ i = d * j}

noncomputable def saganSundaramQ25DescentCount (d m n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun π => saganSundaramQ25Descents π = saganSundaramQ25RequiredDescents d m)).card

/-- Question 2.5 of Sagan and Sundaram, for both formula families at fixed block size. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 0 < d →
    ((∀ m : ℕ, 0 < m →
      saganSundaramQ25OrderedNumber d m =
        (-1 : ℤ) ^ m * (saganSundaramQ25DescentCount d m (d * m) : ℤ)) ↔
     (∀ m : ℕ, 0 < m →
      saganSundaramQ25UnorderedNumber d m =
        (-1 : ℤ) ^ m * (saganSundaramQ25DescentCount d m (d * m - 1) : ℤ)))
