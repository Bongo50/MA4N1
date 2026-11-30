import MA4N1.Defs
import MA4N1.Lemmas
import MA4N1.Sylow1
import MA4N1.Sylow2
import MA4N1.Sylow3
import MA4N1.Sylow4
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Prime.Defs
/-!
# Corollaries

Corollaries proved using Sylow's Theorems
-/
namespace MA4N1
assert_not_exists MA4N1

section

variable (p : ℕ)
variable (hp : Nat.Prime p)
variable (G : Type*) [Finite G] [Group G]

/-  Corollary 3.8 i) in the MA3K4 notes-/
theorem card_syl_p_G_equals_index_N_G_P_in_G
  (P : SylowPSubgroup p hp G)
  (hP : P ∈ syl p hp G) :
  Set.ncard (syl p hp G) =
    (Subgroup.normalizer (P : Set G)).index := by
  sorry

/-  Corollary 3.8 ii) in the MA3K4 notes-/
theorem card_syl_p_G_dvd_G_over_max_p_divisor :
  Set.ncard (syl p hp G) ∣ Nat.card G / (maxPDivisor p hp G) := by
  sorry

/-  Corollary 3.8 iii) in the MA3K4 notes-/
theorem sylow_subgroup_normal_iff_card_syl_p_G_eq_1
  (P : SylowPSubgroup p hp G) :
  P.Normal ↔ Set.ncard (syl p hp G) = 1 := by
  sorry

def F
  (p : ℕ)
  (_hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] :
  Set G := {g | g ≠ 1 ∧ ∃ n : ℕ, orderOf g = p ^ n}

theorem card_F_finite :
  Set.encard (F p hp G) ≠ ⊤ := by
  sorry

/-  Corollary 3.9 i) in the MA3K4 notes-/
theorem F_eq_union_Sylow :
  F p hp G = ⋃ P ∈ (syl p hp G), {p : G | p ∈ (P : Set G) ∧ p ≠ 1} := by
  sorry

/-  Corollary 3.9 ii) inequality in the MA3K4 notes-/
theorem card_F_geq_G_p_minus_one :
  Set.ncard (F p hp G) ≥ (maxPDivisor p hp G) - 1 := by
  sorry

/-  Corollary 3.9 ii) equality in the MA3K4 notes-/
theorem card_F_eq_G_p_minus_one_iff_syl_p_G_eq_1
  (hq : Set.ncard (syl p hp G) = 1) :
  Set.ncard (F p hp G) = (maxPDivisor p hp G) - 1 := by
  sorry

/-  Corollary 3.9 iii) in the MA3K4 notes-/
theorem card_f_eq_syl_p_G_mult_p_minus_one_if_maxPDivisor_eq_p
  (hq : maxPDivisor p hp G = p) :
  Set.ncard (F p hp G) = (Set.ncard (syl p hp G)) * (p - 1) := by
  sorry

end

/-  Corollary of Sylow - all groups with order pq are cyclic-/
theorem groups_of_order_pq_are_cyclic
  (p q : ℕ)
  (hprime : Nat.Prime p ∧ Nat.Prime q)
  (horder : p < q)
  (hdiv : ¬ (p ∣ (q-1)))
  (G : Type*) [Finite G] [Group G]
  (horder : Nat.card G = p * q) :
  IsCyclic G := by
  sorry

/-  Corollary of Sylow that can be proved using S_n-/
theorem wilson_theorem
  (p : ℕ)
  (hp : Nat.Prime p) :
  Nat.ModEq p (Nat.factorial (p-1)) 1 := by
  sorry

/-  Corollary of Sylow - all groups have an element of prime order-/
theorem cauchy_theorem
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Group G] [Finite G]
  (horder : p ∣ Nat.card G) :
  ∃ g : G, orderOf g = p := by
  sorry

/-  The following are explicit examples of "Sylow's Game", which involves proving that groups of a
    certain order are not simple, or that specific groups are simple. -/

/-  Groups of order 20, 56, 36 are simple -/
theorem order_24_not_simple
  (G : Type*) [Finite G] [Group G]
  (hG : Nat.card G = 24) :
  ¬ IsSimpleGroup G := by
  sorry

theorem order_56_not_simple
  (G : Type*) [Finite G] [Group G]
  (hG : Nat.card G = 56) :
  ¬ IsSimpleGroup G := by
  sorry

theorem order_36_not_simple
  (G : Type*) [Finite G] [Group G]
  (hG : Nat.card G = 36) :
  ¬ IsSimpleGroup G := by
  sorry

/-  For n ≥ 5, the group A_n is simple -/
theorem alternating_simple_for_n_geq_5
  (n : ℕ)
  (hn : n ≥ 5) :
  IsSimpleGroup (alternatingGroup (Fin n)) := by
  sorry



end MA4N1
