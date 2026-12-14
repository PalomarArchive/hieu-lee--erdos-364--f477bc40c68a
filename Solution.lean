/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified for the gap variant of Erdős Problem 364.
-/
module

public import Mathlib
import Gap.MovingBound

@[expose] public section

namespace Nat

/-- Every prime factor of a k-full natural number divides it to at least the kth power. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/-- Powerful means 2-full. This convention includes 0 and 1. -/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

open Nat
namespace Erdos364

private theorem mul_powerful {a b : ℕ} (ha : Powerful a) (hb : Powerful b) :
    Powerful (a * b) := by
  intro p hp
  obtain ⟨hpp, hdiv, hn⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨ha0, hb0⟩ := mul_ne_zero_iff.mp hn
  rcases hpp.dvd_mul.mp hdiv with h | h
  · exact dvd_mul_of_dvd_left (ha p (Nat.mem_primeFactors.mpr ⟨hpp, h, ha0⟩)) _
  · exact dvd_mul_of_dvd_right (hb p (Nat.mem_primeFactors.mpr ⟨hpp, h, hb0⟩)) _

private theorem rad_sq {n : ℕ} (hn : 0 < n) (h : Powerful n) :
    n.primeFactors.prod id ^ 2 ≤ n := by
  rw [← Finset.prod_pow]
  refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization hn.ne').symm.le
  apply Finset.prod_le_prod
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  exact Nat.pow_le_pow_right hpr.pos ((hpr.pow_dvd_iff_le_factorization hn.ne').mp (h p hp))

private theorem gap_bound :
    ∃ D : ℕ, 0 < D ∧ ∀ x y z : ℕ, x < y → y < z →
      Powerful x → Powerful y → Powerful z → x < (z - x) ^ D := by
  obtain ⟨C, hC⟩ := LegendreConjecture.Checked.moving_radical
  refine ⟨2 * (C + 6) + 1, by omega, ?_⟩
  intro x y z hxy hyz hx hy hz
  let g := z - x
  have hy0 : 0 < y := by omega
  have hz0 : 0 < z := by omega
  have hg : 2 ≤ g := by unfold g; omega
  change x < g ^ (2 * (C + 6) + 1)
  by_cases hx0 : x = 0
  · rw [hx0]
    exact pow_pos (by omega) _
  have hxpos : 0 < x := by omega
  have hgg : g + 1 ≤ g ^ 2 := by nlinarith
  -- With K = g² − 1, even the minimum possible span g = 2 gives K ≥ 3.
  let d : Fin 3 → ℕ := ![0, y - x, g]
  have hinj : Function.Injective d := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [d, g] <;> omega
  have hd : ∀ i, d i ≤ g ^ 2 - 1 := by
    intro i
    fin_cases i <;> simp [d] <;> unfold g at * <;> omega
  have hg4 : 4 ≤ g ^ 2 := by nlinarith
  have hh := hC x (g ^ 2 - 1) d (by omega) (by omega) hinj hd
  have he : (∏ i, (x + d i)) = x * y * z := by
    simp [Fin.prod_univ_three, d, g, Nat.add_sub_of_le hxy.le,
      Nat.add_sub_of_le (hxy.trans hyz).le, mul_assoc]
  rw [he, Nat.sub_add_cancel (by omega : 1 ≤ g ^ 2)] at hh
  have hr := rad_sq (n := x * y * z) (by positivity) (mul_powerful (mul_powerful hx hy) hz)
  have hz' : z ≤ x * g ^ 2 := by
    have h : z = x + g := by unfold g; omega
    nlinarith
  have hxyz : x * y * z ≤ (x * g ^ 2) ^ 3 := by
    rw [pow_succ, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hz'
  have hb : x ^ 6 * x ≤ x ^ 6 * g ^ (2 * (C + 6)) := calc
    _ = x ^ 7 := by ring
    _ ≤ _ := hh
    _ = (g ^ 2) ^ C * ((x * y * z).primeFactors.prod id ^ 2) ^ 2 := by ring
    _ ≤ (g ^ 2) ^ C * ((x * g ^ 2) ^ 3) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hr.trans hxyz) _)
    _ = _ := by ring
  exact lt_of_le_of_lt (Nat.le_of_mul_le_mul_left hb (by positivity))
    (pow_lt_pow_right₀ (by omega) (Nat.lt_succ_self _))

/-- Some fixed positive power of the kth powerful number is strictly less than
the span from it to the second following powerful number, at every index. -/
theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c := by
  have hi : (Set.ofPred Powerful).Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    refine ⟨(n+1)^2, ?_, by nlinarith⟩
    change Powerful ((n+1)^2)
    intro p hp
    exact pow_dvd_pow_of_dvd ((Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow
      (Nat.dvd_of_mem_primeFactors hp)) _
  obtain ⟨D, hD, h⟩ := gap_bound
  refine ⟨(D : ℝ)⁻¹, by positivity, ?_⟩
  intro k
  have hm := Nat.nth_strictMono hi
  have hs := h _ _ _ (hm (Nat.lt_succ_self k)) (hm (Nat.lt_succ_self (k+1)))
    (Nat.nth_mem_of_infinite hi _) (Nat.nth_mem_of_infinite hi _) (Nat.nth_mem_of_infinite hi _)
  have hl := hm.monotone (by omega : k ≤ k+2)
  rw [← Nat.cast_sub hl, gt_iff_lt, Real.rpow_inv_lt_iff_of_pos
    (by positivity) (by positivity) (by positivity), Real.rpow_natCast]
  exact_mod_cast hs

/-- info: 'Erdos364.erdos_364.variants.strong' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms erdos_364.variants.strong
end Erdos364
