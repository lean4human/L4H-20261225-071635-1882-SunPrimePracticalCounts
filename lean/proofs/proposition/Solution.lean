import Target
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Prime.Basic

def SunCounts.divisors (m : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun d => 0 < d ∧ d ∣ m

def SunCounts.sums (m : ℕ) : Finset ℕ :=
  (divisors m).powerset.image fun ds => ds.sum id

def SunCounts.practical (m : ℕ) : Bool :=
  decide (0 < m) && (List.range (m + 1)).all (fun k => decide (k ∈ sums m))

theorem SunCounts.practical_spec (m : ℕ) : practical m = true ↔ sunPractical m := by
  simp only [practical, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, sunPractical]
  constructor
  · rintro ⟨hpos, sums_cover⟩
    refine ⟨hpos, ?_⟩
    intro k hk
    obtain ⟨ds, hds, hsum⟩ := Finset.mem_image.mp (sums_cover k hk)
    have allowed : ds ⊆ divisors m := Finset.mem_powerset.mp hds
    refine ⟨ds.toList, ds.nodup_toList, ?_, ?_⟩
    · intro d hd
      exact (Finset.mem_filter.mp (allowed (Finset.mem_toList.mp hd))).2
    · rw [← ds.toList_toFinset, List.sum_toFinset _ ds.nodup_toList] at hsum
      simpa only [List.map_id] using hsum
  · rintro ⟨hpos, cover⟩
    refine ⟨hpos, ?_⟩
    intro k hk
    obtain ⟨ds, nd, ok, hsum⟩ := cover k hk
    refine Finset.mem_image.mpr ⟨ds.toFinset, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro d hd
      obtain ⟨hp, dvd⟩ := ok d (List.mem_toFinset.mp hd)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have bound := Nat.le_of_dvd hpos dvd
        omega), hp, dvd⟩
    · rw [List.sum_toFinset _ nd]
      simpa only [List.map_id] using hsum

def SunCounts.allowed (p : ℕ) : Bool := decide (p = 1 ∨ p % 2 = 1 ∧ p.Prime)

theorem SunCounts.allowed_spec (p : ℕ) : allowed p = true ↔ sunAllowed p := by
  rw [allowed, decide_eq_true_eq, sunAllowed]
  constructor
  · rintro (rfl | ⟨odd, prime⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨prime.two_le, odd, prime.eq_one_or_self_of_dvd⟩
  · rintro (rfl | ⟨lo, odd, divisors⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨odd, Nat.prime_def_lt.mpr ⟨lo, fun d hd dvd =>
        (divisors d dvd).resolve_right (Nat.ne_of_lt hd)⟩⟩

abbrev SunCounts.Quad := ℕ × ℕ × ℕ × ℕ

def SunCounts.value (t : Quad) : ℕ :=
  let (p, q, r, s) := t
  3 * ((p - 1) / 2) ^ 4 + (q - 1) ^ 2 / 2 + (r - 1) ^ 2 / 4 + s ^ 2

theorem SunCounts.bounds {p q r s n : ℕ} (hn : n ≤ 100)
    (h : value (p, q, r, s) = n) : p < 7 ∧ q < 16 ∧ r < 22 ∧ s < 11 := by
  change 3 * ((p - 1) / 2) ^ 4 + (q - 1) ^ 2 / 2 + (r - 1) ^ 2 / 4 + s ^ 2 = n at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra outside
    have power : 3 ^ 4 ≤ ((p - 1) / 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  · by_contra outside
    have power : 15 ^ 2 ≤ (q - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · by_contra outside
    have power : 21 ^ 2 ≤ (r - 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  · by_contra outside
    have power : 11 ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega

def SunCounts.choices (P Q R S : List ℕ) : List Quad :=
  P ×ˢ (Q ×ˢ (R ×ˢ S))

def SunCounts.pool : List Quad :=
  choices [1,3,5] [1,3,5,7,11,13] [1,3,5,7,11,13,17,19] [1,2,3,4,6,8,9,10]

theorem SunCounts.pool_eq :
    pool = choices ((List.range 7).filter allowed) ((List.range 16).filter allowed)
      ((List.range 22).filter allowed) ((List.range 11).filter (fun s => practical (2 * s))) := by
  have p : (List.range 7).filter allowed = [1,3,5] := by decide +kernel
  have q : (List.range 16).filter allowed = [1,3,5,7,11,13] := by decide +kernel
  have r : (List.range 22).filter allowed = [1,3,5,7,11,13,17,19] := by decide +kernel
  have s : (List.range 11).filter (fun s => practical (2 * s)) = [1,2,3,4,6,8,9,10] := by
    decide +kernel
  rw [p, q, r, s]
  rfl

def SunCounts.representations (n : ℕ) : List Quad :=
  pool.filter fun t => decide (value t = n)

theorem SunCounts.pool_nodup : pool.Nodup := by
  unfold pool choices
  apply List.Nodup.product (by decide)
  apply List.Nodup.product (by decide)
  exact List.Nodup.product (by decide) (by decide)

theorem SunCounts.mem_representations {n : ℕ} (hn : n ≤ 100) (t : Quad) :
    t ∈ representations n ↔ sunFirst n t := by
  rcases t with ⟨p,q,r,s⟩
  rw [representations, List.mem_filter, pool_eq, choices,
    List.mem_product, List.mem_product, List.mem_product]
  simp only [List.mem_filter, List.mem_range, allowed_spec, practical_spec,
    sunFirst, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨_, hp⟩, ⟨_, hq⟩, ⟨_, hr⟩, _, hs⟩, heq⟩
    exact ⟨hp, hq, hr, hs, heq.symm⟩
  · rintro ⟨hp, hq, hr, hs, heq⟩
    have exactValue : value (p, q, r, s) = n := heq.symm
    obtain ⟨bp, bq, br, bs⟩ := bounds hn exactValue
    exact ⟨⟨⟨bp, hp⟩, ⟨bq, hq⟩, ⟨br, hr⟩, bs, hs⟩, exactValue⟩

def SunCounts.data : List Nat :=
  [1,1,1,3,3,2,4,3,3,6,2,5,8,1,5,6,2,6,4,5,6,4,5,3,4,5,3,6,4,2,7,1,1,6,
     1,4,6,3,5,5,3,5,4,3,7,2,5,6,2,4,4,6,4,5,9,3,5,11,3,6,8,2,10,4,4,11,6,
     8,5,9,5,4,11,5,7,13,5,3,9,5,5,11,7,10,13,8,9,8,7,15,8,8,14,4,8,4,4,6,3,11]

theorem SunCounts.all_counts :
    ∀ i : Fin data.length, (representations (i.val + 1)).length = data.get i := by
  decide +kernel

theorem wishpool_solution : wishpool_target_prop := by
  change ∀ i : Fin SunCounts.data.length, sunExact (i.val + 1) (SunCounts.data.get i)
  intro i
  have size : SunCounts.data.length = 100 := by decide
  have bounded : i.val + 1 ≤ 100 := by
    have h := i.isLt
    omega
  exact ⟨SunCounts.representations (i.val + 1), SunCounts.pool_nodup.filter _,
    SunCounts.all_counts i, SunCounts.mem_representations bounded⟩
