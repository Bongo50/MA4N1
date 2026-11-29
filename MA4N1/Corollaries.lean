import MA4N1.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Prime.Defs
/-!
# Corollaries

Corollaries proved using Sylow's Theorems
-/
namespace MA4N1
assert_not_exists MA4N1

/-  Corollary 3.8 i) in the MA3K4 notes-/
theorem card_syl_p_G_equals_index_N_G_P_in_G
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Group G] [Finite G]
  (P : SylowPSubgroup p hp G)
  (hP : P ∈ syl p hp G) :
  Set.ncard (syl p hp G) =
    (Subgroup.normalizer (P : Set G)).index := by
  sorry

/-  Corollary 3.8 ii) in the MA3K4 notes-/
theorem card_syl_p_G_dvd_G_over_max_p_divisor
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Group G] [Finite G] :
  Set.ncard (syl p hp G) ∣ Nat.card G / (maxPDivisor p hp G) := by
  sorry

/-  Corollary 3.8 iii) in the MA3K4 notes-/
theorem sylow_subgroup_normal_iff_card_syl_p_G_eq_1
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G]
  (P : SylowPSubgroup p hp G) :
  P.Normal ↔ Set.ncard (syl p hp G) = 1 := by
  sorry

def F
  (p : ℕ)
  (_hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] :
  Set G := {g | g ≠ 1 ∧ ∃ n : ℕ, orderOf g = p ^ n}

#check F

theorem card_F_finite
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] :
  Set.encard (F p hp G) ≠ ⊤ := by
  sorry

/-  Corollary 3.9 i) in the MA3K4 notes-/
theorem F_eq_union_Sylow
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] :
  F p hp G = ⋃ P ∈ (syl p hp G), {p : G | p ∈ (P : Set G) ∧ p ≠ 1} := by
  sorry

/-  Corollary 3.9 ii) inequality in the MA3K4 notes-/
theorem card_F_geq_G_p_minus_one
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] :
  Set.ncard (F p hp G) ≥ (maxPDivisor p hp G) - 1 := by
  sorry

/-  Corollary 3.9 ii) equality in the MA3K4 notes-/
theorem card_F_eq_G_p_minus_one_iff_syl_p_G_eq_1
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G]
  (hq : Set.ncard (syl p hp G) = 1) :
  Set.ncard (F p hp G) = (maxPDivisor p hp G) - 1 := by
  sorry

/-  Corollary 3.9 iii) in the MA3K4 notes-/
theorem card_f_eq_syl_p_G_mult_p_minus_one_if_maxPDivisor_eq_p
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G]
  (hq : maxPDivisor p hp G = p) :
  Set.ncard (F p hp G) = (Set.ncard (syl p hp G)) * (p - 1) := by
  sorry

end MA4N1
