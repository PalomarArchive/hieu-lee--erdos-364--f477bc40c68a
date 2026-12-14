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

public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Erdős 364, the spacing variant

The enumeration starts at index zero and includes zero. The inequality allows
a span of two for small terms. Excluding three consecutive powerful integers
at every height is a separate question.
-/

@[expose] public section

namespace Nat

/-- Every prime factor of a k-full natural number divides it to at least the kth power. -/
def Full (k : ℕ) (n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n

/-- Powerful means 2-full. This convention includes 0 and 1. -/
abbrev Powerful : ℕ → Prop := (2).Full

end Nat

open Nat
namespace Erdos364

/-- Some fixed positive power of the kth powerful number is strictly less than
the span from it to the second following powerful number, at every index. -/
theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c := by
  sorry

end Erdos364
