import PrimePracticalRange

namespace SunPrimePracticalFinite

theorem coverage_through_ten_million (n : ℕ) (hn : n ≤ 10000000) (hp : 0 < n) :
    ∃ tuple : ℕ × ℕ × ℕ × ℕ, sunFirst n tuple :=
  certifiedRange n hn hp

theorem practical_double {m : ℕ} (h : sunPractical m) : sunPractical (2 * m) := by
  obtain ⟨hm, cover⟩ := h
  refine ⟨by omega, ?_⟩
  intro k hk
  obtain ⟨ds, hnd, hmem, hsum⟩ := cover (k / 2) (by omega)
  let doubled := ds.map (2 * ·)
  have hd : doubled.Nodup := hnd.map (by
    intro a b hab
    change 2 * a = 2 * b at hab
    omega)
  have hs : doubled.sum = 2 * (k / 2) := by
    unfold doubled
    rw [List.sum_map_mul_left, show (ds.map fun x => x) = ds from List.map_id ds, hsum]
  have hds : ∀ d ∈ doubled, 0 < d ∧ d ∣ 2 * m := by
    intro d hdmem
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hdmem
    exact ⟨by have := (hmem a ha).1; omega, Nat.mul_dvd_mul_left 2 (hmem a ha).2⟩
  by_cases he : k % 2 = 0
  · exact ⟨doubled, hd, hds, by omega⟩
  · refine ⟨1 :: doubled, List.nodup_cons.mpr ⟨?_, hd⟩, ?_, by simp only [List.sum_cons]; omega⟩
    · intro hdmem
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hdmem
      omega
    · intro d hdmem
      rcases List.mem_cons.mp hdmem with rfl | hdmem
      · exact ⟨by decide, one_dvd _⟩
      · exact hds d hdmem


theorem powers_of_four_covered (k : ℕ) :
    sunFirst (4^k) (1, 1, 1, 2^k) := by
  have h : sunPractical (2 * 2^k) := by
    suffices ∀ k : ℕ, sunPractical (2 * 2^k) by exact this k
    intro k
    induction k with
    | zero => exact practical_of_certificate (ds := [1, 2]) (by decide) (by decide +kernel)
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, mul_comm _ 2]
      exact practical_double ih
  have h1 : sunAllowed 1 := Or.inl rfl
  refine ⟨h1, h1, h1, h, ?_⟩
  norm_num
  rw [← pow_mul, mul_comm k 2, pow_mul, show (2 : ℕ)^2 = 4 by decide]

end SunPrimePracticalFinite

#print axioms SunPrimePracticalFinite.coverage_through_ten_million
#print axioms SunPrimePracticalFinite.powers_of_four_covered
