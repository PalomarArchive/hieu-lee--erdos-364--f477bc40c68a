module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Radical.NatInt

public import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Tactic.Ring

public section

namespace LegendreConjecture

/-- The constant-multiple form of classical ABC, with the radical written as a prime product. -/
@[expose] def ClassicalAbc : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → 0 < c → ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
    (c : ℝ) < K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

theorem abc_integer_bound (h : ClassicalAbc) (d : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
      c ^ d ≤ K * ((a * b * c).primeFactors.prod id) ^ (d + 1) := by
  have hdReal : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨K, hK⟩ := h (1 / (d : ℝ)) (div_pos zero_lt_one hdReal)
  refine ⟨Nat.ceil K ^ d, ?_⟩
  have hExponent : (1 + 1 / (d : ℝ)) * (d : ℝ) = ((d + 1 : ℕ) : ℝ) := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ hdReal.ne', Nat.cast_add, Nat.cast_one]
  intro a b c ha hb hab hcop
  have hc : 0 < c := hab ▸ Nat.add_pos_left ha b
  have hac : a.Coprime c := hab ▸ Nat.coprime_self_add_right.mpr hcop
  have hbc : b.Coprime c := hab ▸ Nat.coprime_add_self_right.mpr hcop.symm
  have hPairwise : ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
    refine Set.pairwise_insert_of_symm.mpr ⟨Set.pairwise_pair_of_symm.mpr fun _ ↦ hbc, ?_⟩
    intro x hx _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hcop
    · exact hac
  let r := (a * b * c).primeFactors.prod id
  have hr : 0 ≤ (r : ℝ) := Nat.cast_nonneg r
  have hBound : (c : ℝ) ≤ (Nat.ceil K : ℝ) * (r : ℝ) ^ (1 + 1 / (d : ℝ)) :=
    (hK a b c ha hb hc hPairwise hab).le.trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil K) (Real.rpow_nonneg hr _))
  have hPower := pow_le_pow_left₀ (Nat.cast_nonneg c : 0 ≤ (c : ℝ)) hBound d
  rw [mul_pow, ← Real.rpow_mul_natCast hr, hExponent, Real.rpow_natCast] at hPower
  exact_mod_cast hPower

theorem primeFactors_prod_eq_radical (m : ℕ) :
    m.primeFactors.prod id = UniqueFactorizationMonoid.radical m :=
  Nat.radical_eq_prod_primeFactors.symm

/-- Remove the gcd from a pair before applying an integer abc bound. -/
theorem abc_max_pow_le {k K A B R : ℕ}
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      a.Coprime b → a.Coprime c → b.Coprime c → a + b = c →
      c ^ k ≤ K * (a * b * c).primeFactors.prod id ^ (k + 1))
    (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B) (hR : 0 < R)
    (hsupport : (A * B).primeFactors ⊆ R.primeFactors) :
    (max A B) ^ k ≤ K * R ^ (k + 1) * (Nat.dist A B) ^ (k + 1) := by
  let a := min A B
  let b := max A B
  have ha : 0 < a := lt_min hA hB
  have hab : a < b := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [a, b, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [a, b, min_eq_right h.le, max_eq_left h.le] using h
  obtain ⟨g, u, v, hg, huv, hu, hv⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hu_pos : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega, hu] at ha
  have huv_lt : u < v := Nat.lt_of_mul_lt_mul_right (by rwa [← hu, ← hv])
  have hv_pos : 0 < v := hu_pos.trans huv_lt
  let d := v - u
  have hd : 0 < d := Nat.sub_pos_of_lt huv_lt
  have hsum : u + d = v := by omega
  have hdist : Nat.dist A B = d * g := by
    rw [Nat.dist_eq_max_sub_min]
    change b - a = d * g
    rw [hv, hu, Nat.sub_mul]
  have hud : u.Coprime d := by
    rw [← Nat.coprime_self_add_right, hsum]
    exact huv
  have hdv : d.Coprime v := by
    rw [← hsum, Nat.coprime_add_self_right]
    exact hud.symm
  have huv_dvd : u * v ∣ A * B := by
    rw [← min_mul_max A B]
    exact Nat.mul_dvd_mul ⟨g, hu⟩ ⟨g, hv⟩
  have hsubset : (u * d * v).primeFactors ⊆ (R * d).primeFactors := by
    rw [show u * d * v = u * v * d by ac_rfl,
      Nat.primeFactors_mul (Nat.mul_pos hu_pos hv_pos).ne' hd.ne',
      Nat.primeFactors_mul hR.ne' hd.ne']
    exact Finset.union_subset_union_left
      ((Nat.primeFactors_mono huv_dvd (Nat.mul_pos hA hB).ne').trans hsupport)
  have hrad : (u * d * v).primeFactors.prod id ≤ R * d :=
    Nat.le_of_dvd (Nat.mul_pos hR hd)
      ((Finset.prod_dvd_prod_of_subset _ _ id hsubset).trans (Nat.prod_primeFactors_dvd _))
  change b ^ k ≤ _
  calc
    b ^ k = v ^ k * g ^ k := by rw [hv, mul_pow]
    _ ≤ (K * (R * d) ^ (k + 1)) * g ^ k :=
      Nat.mul_le_mul_right _ ((habc u d v hu_pos hd hv_pos hud huv hdv hsum).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad (k + 1))))
    _ ≤ (K * (R * d) ^ (k + 1)) * g ^ (k + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hg (Nat.le_succ k))
    _ = K * R ^ (k + 1) * (Nat.dist A B) ^ (k + 1) := by rw [hdist]; ring

end LegendreConjecture
