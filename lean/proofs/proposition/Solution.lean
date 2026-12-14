-- trureturing-ref: 4279a5fba4560ce97da80aec773c1389ed171913
import Target
import D5.S3.Combinatorics.Partitions.SaganSundaramMobiusEquivalence

open Finset SaganMobius
open scoped BigOperators

private theorem isCutChain_iff {d n : ℕ} (cuts : Finset (Finset (Fin n))) :
    saganSundaramQ25IsCutChain d cuts ↔
      (∀ c ∈ cuts, c.Nonempty ∧ c ⊂ (univ : Finset (Fin n)) ∧ d ∣ c.card) ∧
      (∀ c ∈ cuts, ∀ e ∈ cuts, c ⊆ e ∨ e ⊆ c) := by
  constructor
  · rintro ⟨hvalid, hchain⟩
    refine ⟨?_, hchain⟩
    intro c hc
    obtain ⟨hpos, hproper, hdvd⟩ := hvalid c hc
    have hcut : c ⊂ (univ : Finset (Fin n)) := by
      apply lt_of_le_of_ne (subset_univ c)
      intro heq
      exact hproper.ne (by simp [heq])
    exact ⟨card_pos.mp hpos, hcut, hdvd⟩
  · rintro ⟨hvalid, hchain⟩
    refine ⟨?_, hchain⟩
    intro c hc
    obtain ⟨hpos, hproper, hdvd⟩ := hvalid c hc
    exact ⟨card_pos.mpr hpos,
      by simpa only [card_univ, Fintype.card_fin] using card_lt_card hproper, hdvd⟩

private theorem orderedNumber_eq (d m : ℕ) :
    saganSundaramQ25OrderedNumber d m = CutChain.orderedNumber d m := by
  classical
  rw [CutChain.orderedNumber]
  by_cases hzero : d * m = 0
  · have hempty : ¬ (univ : Finset (Fin (d * m))).Nonempty := by
      intro hs
      have hpos : 0 < d * m := by
        simpa only [card_univ, Fintype.card_fin] using card_pos.mpr hs
      exact (Nat.ne_of_gt hpos) hzero
    rw [CutChain.number, if_neg hempty]
    simp only [saganSundaramQ25OrderedNumber, if_pos hzero]
  · have hs : (univ : Finset (Fin (d * m))).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hzero⟩, mem_univ _⟩
    simp only [saganSundaramQ25OrderedNumber, if_neg hzero]
    rw [CutChain.number_eq_sum]
    symm
    apply sum_bij (fun (x : CutChain d (univ : Finset (Fin (d * m)))) _ =>
      OrderDual.ofDual x.val)
    · intro x _
      exact mem_filter.mpr ⟨mem_univ _, (isCutChain_iff _).mpr x.property⟩
    · intro x _ y _ h
      exact Subtype.ext h
    · intro cuts hcuts
      exact ⟨⟨OrderDual.toDual cuts, (isCutChain_iff cuts).mp (mem_filter.mp hcuts).2⟩,
        mem_univ _, rfl⟩
    · intro x _
      simp only [CutChain.weight, if_pos hs]

private theorem isPartition_of_divisible {d n : ℕ}
    (p : Divisible d (univ : Finset (Fin n))) :
    saganSundaramQ25IsPartition d p.val.parts := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    exact ⟨card_pos.mpr (p.val.nonempty_of_mem_parts hb), p.property b hb⟩
  · intro b hb c hc hne
    exact p.val.disjoint hb hc hne
  · intro x
    exact p.val.exists_mem (mem_univ x)

private def divisibleOfBlocks {d n : ℕ} {blocks : Finset (Finset (Fin n))}
    (h : saganSundaramQ25IsPartition d blocks) :
    Divisible d (univ : Finset (Fin n)) := by
  obtain ⟨hblock, hdisjoint, hcover⟩ := h
  refine ⟨{ parts := blocks, supIndep := ?_, sup_parts := ?_, bot_notMem := ?_ },
    fun b hb => (hblock b hb).2⟩
  · apply Set.PairwiseDisjoint.supIndep
    intro b hb c hc hne
    exact hdisjoint b hb c hc hne
  · ext x
    simp only [mem_sup, id_eq, mem_univ, iff_true]
    exact hcover x
  · intro hempty
    exact (card_pos.mp (hblock ∅ hempty).1).ne_empty rfl

private theorem unorderedNumber_eq {d m : ℕ} (hn : 0 < d * m) :
    saganSundaramQ25UnorderedNumber d m = CutChain.unorderedNumber d m := by
  classical
  have hs : (univ : Finset (Fin (d * m))).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  simp only [saganSundaramQ25UnorderedNumber, CutChain.unorderedNumber, dif_pos hn]
  rw [Divisible.number_eq_sum]
  symm
  apply sum_bij (fun (p : Divisible d (univ : Finset (Fin (d * m)))) _ => p.val.parts)
  · intro p _
    exact mem_filter.mpr ⟨mem_univ _, isPartition_of_divisible p⟩
  · intro p _ q _ h
    exact Subtype.ext (Finpartition.ext h)
  · intro blocks hblocks
    exact ⟨divisibleOfBlocks (mem_filter.mp hblocks).2, mem_univ _, rfl⟩
  · intro p _
    have hpos : 0 < p.val.parts.card := card_pos.mpr (p.val.parts_nonempty hs.ne_empty)
    have hpow : -((-1 : ℤ) ^ (p.val.parts.card - 1)) = (-1 : ℤ) ^ p.val.parts.card := by
      calc
        _ = (-1 : ℤ) ^ (p.val.parts.card - 1 + 1) := by rw [pow_succ, Int.mul_neg_one]
        _ = _ := congrArg (fun k : ℕ => (-1 : ℤ) ^ k) (by omega)
    simp only [Insertion.weight, ← Int.neg_mul, hpow]

private theorem descent_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) :
    k ∈ saganSundaramQ25Descents π ↔ SaganSundaram.Descent π k := by
  change (∃ a b : Fin n, a.val + 1 = k ∧ b.val = k ∧ π b < π a) ↔ _
  constructor
  · rintro ⟨a, b, ha, hb, hπ⟩
    have hbnd := b.isLt
    have hk : 0 < k ∧ k < n := ⟨by omega, by omega⟩
    have hleft : (⟨k - 1, lt_of_le_of_lt (Nat.sub_le k 1) hk.2⟩ : Fin n) = a := by
      apply Fin.ext
      change k - 1 = a.val
      omega
    have hright : (⟨k, hk.2⟩ : Fin n) = b := Fin.ext hb.symm
    exact ⟨hk, by simpa only [hleft, hright] using hπ⟩
  · rintro ⟨hk, hπ⟩
    refine ⟨⟨k - 1, by have := hk.2; omega⟩, ⟨k, hk.2⟩, ?_, rfl, hπ⟩
    change k - 1 + 1 = k
    have := hk.1
    omega

private theorem exactDescent_iff {d m n : ℕ} (hd : 0 < d) (π : Equiv.Perm (Fin n)) :
    saganSundaramQ25Descents π = saganSundaramQ25RequiredDescents d m ↔
      SaganSundaram.Exact d m π := by
  have required (k : ℕ) :
      k ∈ saganSundaramQ25RequiredDescents d m ↔ SaganSundaram.Pattern d m k :=
    (SaganSundaram.pattern_iff d m k hd).symm
  constructor
  · intro h k
    rw [← descent_iff π k, ← required k, h]
  · intro h
    apply Set.ext
    intro k
    exact (descent_iff π k).trans ((h k).trans (required k).symm)

private theorem descentCount_eq {d : ℕ} (hd : 0 < d) (m n : ℕ) :
    saganSundaramQ25DescentCount d m n = Fintype.card (SaganSundaram.Words d m n) := by
  classical
  let s := (univ : Finset (Equiv.Perm (Fin n))).filter
    (fun π => saganSundaramQ25Descents π = saganSundaramQ25RequiredDescents d m)
  let e : s ≃ SaganSundaram.Words d m n :=
    { toFun := fun π =>
        ⟨π.val, (exactDescent_iff hd π.val).mp (mem_filter.mp π.property).2⟩
      invFun := fun π =>
        ⟨π.val, mem_filter.mpr ⟨mem_univ _, (exactDescent_iff hd π.val).mpr π.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change s.card = Fintype.card (SaganSundaram.Words d m n)
  exact (Fintype.card_coe s).symm.trans (Fintype.card_congr e)

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  have hOrdered :
      (∀ m : ℕ, 0 < m → saganSundaramQ25OrderedNumber d m =
        (-1 : ℤ) ^ m * (saganSundaramQ25DescentCount d m (d * m) : ℤ)) ↔
      (∀ m : ℕ, 0 < m → CutChain.orderedNumber d m = SaganSundaram.signedA d m) := by
    apply forall_congr'
    intro m
    apply imp_congr_right
    intro _
    simp only [orderedNumber_eq, descentCount_eq hd, SaganSundaram.signedA, SaganSundaram.A]
  have hUnordered :
      (∀ m : ℕ, 0 < m → saganSundaramQ25UnorderedNumber d m =
        (-1 : ℤ) ^ m * (saganSundaramQ25DescentCount d m (d * m - 1) : ℤ)) ↔
      (∀ m : ℕ, 0 < m → CutChain.unorderedNumber d m = SaganSundaram.signedB d m) := by
    apply forall_congr'
    intro m
    apply imp_congr_right
    intro hm
    simp only [unorderedNumber_eq (Nat.mul_pos hd hm), descentCount_eq hd,
      SaganSundaram.signedB, SaganSundaram.B]
  exact hOrdered.trans ((SaganSundaram.question_2_5_exact hd).trans hUnordered.symm)
