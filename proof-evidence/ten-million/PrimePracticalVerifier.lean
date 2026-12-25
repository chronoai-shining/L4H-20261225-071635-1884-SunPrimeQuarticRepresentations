import Target
import Mathlib

namespace SunPrimePracticalFinite

/-- Test an increasing divisor list. Each new divisor must be at most
one greater than the sum accumulated so far. -/
def covers (m : ℕ) (last total : ℕ) : List ℕ → Bool
  | [] => decide (m ≤ total)
  | d :: ds => decide (last < d ∧ d ∣ m ∧ d ≤ total + 1) && covers m d (total + d) ds

private def Prefix (m last total : ℕ) : Prop :=
  ∀ k ≤ total, ∃ ds : List ℕ, ds.Nodup ∧
    (∀ d ∈ ds, 0 < d ∧ d ∣ m ∧ d ≤ last) ∧ ds.sum = k

private theorem extend {m last total d : ℕ} (h : Prefix m last total)
    (hld : last < d) (hd : d ∣ m) (hle : d ≤ total + 1) : Prefix m d (total + d) := by
  intro k hk
  by_cases hold : k ≤ total
  · obtain ⟨ds, hnd, hds, hsum⟩ := h k hold
    exact ⟨ds, hnd, fun a ha => ⟨(hds a ha).1, (hds a ha).2.1, (hds a ha).2.2.trans hld.le⟩, hsum⟩
  · have hdk : d ≤ k := by omega
    obtain ⟨ds, hnd, hds, hsum⟩ := h (k - d) (by omega)
    refine ⟨d :: ds, List.nodup_cons.mpr ⟨?_, hnd⟩, ?_, ?_⟩
    · exact fun hmem => (not_le_of_gt hld) (hds d hmem).2.2
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨Nat.zero_lt_of_lt hld, hd, le_rfl⟩
      · exact ⟨(hds a ha).1, (hds a ha).2.1, (hds a ha).2.2.trans hld.le⟩
    · simp only [List.sum_cons, hsum]
      omega

private theorem certificate_sound (m : ℕ) (ds : List ℕ) :
    ∀ last total, Prefix m last total → covers m last total ds = true → Prefix m m m := by
  induction ds with
  | nil =>
    intro last total h hc k hk
    have hmt : m ≤ total := by simpa [covers] using hc
    obtain ⟨r, hr, hmem, hsum⟩ := h k (hk.trans hmt)
    refine ⟨r, hr, ?_, hsum⟩
    intro a ha
    obtain ⟨hp, hd, _⟩ := hmem a ha
    by_cases hm : m = 0
    · have hsum0 : r.sum = 0 := by omega
      exact False.elim ((Nat.ne_of_gt hp) (List.sum_eq_zero_iff.mp hsum0 a ha))
    · exact ⟨hp, hd, Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd⟩
  | cons d ds ih =>
    intro last total h hc
    simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hlt, hd, hgap⟩, hh⟩ := hc
    exact ih d (total + d) (extend h hlt hd hgap) hh

theorem practical_of_certificate {m : ℕ} {ds : List ℕ}
    (hm : 0 < m) (h : covers m 0 0 ds = true) : sunPractical m := by
  refine ⟨hm, ?_⟩
  have hp : Prefix m 0 0 := by
    intro k hk
    have hz : k = 0 := by omega
    subst k
    exact ⟨[], by simp, by simp, rfl⟩
  intro k hk
  obtain ⟨xs, hxs, hf, hsum⟩ := certificate_sound m ds 0 0 hp h k hk
  exact ⟨xs, hxs, fun a ha => ⟨(hf a ha).1, (hf a ha).2.1⟩, hsum⟩

theorem allowed_following_prime (x : ℕ) (h : x = 0 ∨ Nat.Prime (2 * x + 1)) :
    sunAllowed (2 * x + 1) := by
  rcases h with rfl | hp
  · exact Or.inl rfl
  · refine Or.inr ⟨hp.two_le, by omega, ?_⟩
    exact fun d hd => (Nat.dvd_prime hp).mp hd

abbrev PrimeIndex := {x : ℕ // x = 0 ∨ Nat.Prime (2 * x + 1)}

def primeOffsets (xs : List PrimeIndex) (coefficient : ℕ) : List ℕ :=
  xs.map fun x => coefficient * x.val ^ 2

theorem primeOffsets_sound {xs : List PrimeIndex} {c n : ℕ} (hn : n ∈ primeOffsets xs c) :
    ∃ x, sunAllowed (2 * x + 1) ∧ n = c * x ^ 2 := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
  exact ⟨x.val, allowed_following_prime x.val x.property, rfl⟩

def shiftUnion (base : ℕ) (offsets : List ℕ) : ℕ :=
  offsets.foldl (fun acc u => acc ||| (base <<< u)) 0

/-- Every set bit in a union of shifts comes from one of the given offsets. -/
theorem shiftUnion_sound {base : ℕ} {offsets : List ℕ} {n : ℕ}
    (h : (shiftUnion base offsets).testBit n = true) :
    ∃ u ∈ offsets, ∃ j, base.testBit j = true ∧ n = j + u := by
  let Q := fun (offsets : List ℕ) (i : ℕ) =>
    ∃ u ∈ offsets, ∃ j, base.testBit j = true ∧ i = j + u
  have step (us : List ℕ) (acc : ℕ)
      (ha : ∀ i, acc.testBit i = true → Q offsets i) (hs : ∀ u ∈ us, u ∈ offsets) :
      ∀ i, (us.foldl (fun t u => t ||| (base <<< u)) acc).testBit i = true → Q offsets i := by
    induction us generalizing acc with
    | nil => exact ha
    | cons u us ih =>
      apply ih
      · intro i hi
        simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true, decide_eq_true_iff] at hi
        rcases hi with hi | ⟨hu, hb⟩
        · exact ha _ hi
        · exact ⟨u, hs u (by simp), i - u, hb, by omega⟩
      · exact fun v hv => hs v (List.mem_cons_of_mem _ hv)
  exact step offsets 0 (by simp) (fun _ => id) n h


def truncatedShiftUnion (base limit : ℕ) (offsets : List ℕ) : ℕ :=
  let mask := 2 ^ limit - 1
  offsets.foldl (fun acc u => (acc ||| (base <<< u)) &&& mask) 0

theorem truncatedShift_sound {base limit : ℕ} {offsets : List ℕ} {n : ℕ}
    (h : (truncatedShiftUnion base limit offsets).testBit n = true) :
    ∃ u ∈ offsets, ∃ j, base.testBit j = true ∧ n = j + u := by
  let Q := fun (i : ℕ) => ∃ u ∈ offsets, ∃ j, base.testBit j = true ∧ i = j + u
  have step (us : List ℕ) (acc : ℕ)
      (ha : ∀ i, acc.testBit i = true → Q i) (hs : ∀ u ∈ us, u ∈ offsets) :
      ∀ i, (us.foldl (fun t u => (t ||| (base <<< u)) &&& (2 ^ limit - 1)) acc).testBit i = true →
        Q i := by
    induction us generalizing acc with
    | nil => exact ha
    | cons u us ih =>
      apply ih
      · intro i hi
        simp only [Nat.testBit_and, Bool.and_eq_true] at hi
        have hb := hi.1
        simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
          Bool.and_eq_true, decide_eq_true_iff] at hb
        rcases hb with hb | ⟨hu, hb⟩
        · exact ha _ hb
        · exact ⟨u, hs u (by simp), i - u, hb, by omega⟩
      · exact fun v hv => hs v (List.mem_cons_of_mem _ hv)
  exact step offsets 0 (by simp) (fun _ => id) n h


def squareOffsets (terms : List (ℕ × List ℕ)) : List ℕ :=
  terms.filterMap fun (s, ds) =>
    if 0 < s ∧ covers (2 * s) 0 0 ds = true then some (s ^ 2) else none

def primeQuarticOffsets (xs : List PrimeIndex) : List ℕ :=
  xs.map fun x => 3 * x.val ^ 4

theorem squareOffsets_sound {rows : List (ℕ × List ℕ)} {n : ℕ}
    (hn : n ∈ squareOffsets rows) :
    ∃ s, sunPractical (2 * s) ∧ n = s ^ 2 := by
  obtain ⟨⟨s, ds⟩, _, h⟩ := List.mem_filterMap.mp hn
  dsimp only at h
  split at h <;> rename_i hc
  · exact ⟨s, practical_of_certificate (by omega) hc.2, (Option.some.inj h).symm⟩
  · contradiction

theorem primeQuarticOffsets_sound {xs : List PrimeIndex} {n : ℕ}
    (hn : n ∈ primeQuarticOffsets xs) :
    ∃ x, sunAllowed (2 * x + 1) ∧ n = 3 * x ^ 4 := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hn
  exact ⟨x.val, allowed_following_prime x.val x.property, rfl⟩

def Represents (n : ℕ) : Prop :=
  ∃ tuple : ℕ × ℕ × ℕ × ℕ, sunFirst n tuple

def verifiedBits (limit : ℕ) (squareRows : List (ℕ × List ℕ))
    (quarticRows primeRows doubleRows : List PrimeIndex) : ℕ :=
  truncatedShiftUnion
    (truncatedShiftUnion
      (truncatedShiftUnion (shiftUnion 1 (squareOffsets squareRows)) limit
        (primeQuarticOffsets quarticRows)) limit
      (primeOffsets primeRows 1)) limit
    (primeOffsets doubleRows 2)

theorem certify (limit : ℕ) (squareRows : List (ℕ × List ℕ))
    (quarticRows primeRows doubleRows : List PrimeIndex)
    (h : verifiedBits limit squareRows quarticRows primeRows doubleRows ||| 1 = 2 ^ limit - 1) :
    ∀ n < limit, 0 < n → Represents n := by
  intro n hn hpos
  have hb := congrArg (fun v : ℕ => v.testBit n) h
  simp only [Nat.testBit_two_pow_sub_one, decide_eq_true hn, Nat.testBit_or, Bool.or_eq_true,
    Nat.testBit_one_eq_true_iff_self_eq_zero, hpos.ne', or_false] at hb
  obtain ⟨q2, hq, i, hi, rfl⟩ := truncatedShift_sound hb
  obtain ⟨r2, hr, j, hj, rfl⟩ := truncatedShift_sound hi
  obtain ⟨p4, hp, k, hk, rfl⟩ := truncatedShift_sound hj
  obtain ⟨s2, hs, l, hl, rfl⟩ := shiftUnion_sound hk
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hl
  subst l
  obtain ⟨x, hx, rfl⟩ := primeQuarticOffsets_sound hp
  obtain ⟨y, hy, rfl⟩ := primeOffsets_sound hq
  obtain ⟨z, hz, rfl⟩ := primeOffsets_sound hr
  obtain ⟨s, hsp, rfl⟩ := squareOffsets_sound hs
  refine ⟨(2*x+1, 2*y+1, 2*z+1, s), hx, hy, hz, hsp, ?_⟩
  simp only [Nat.add_sub_cancel, zero_add, one_mul, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hy₂ : ((2*y)^2)/2 = 2*y^2 := by
    rw [show (2*y)^2 = 2*(2*y^2) by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have hz₂ : ((2*z)^2)/4 = z^2 := by
    rw [show (2*z)^2 = 4*z^2 by ring, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  rw [hy₂, hz₂]
  ring

end SunPrimePracticalFinite
