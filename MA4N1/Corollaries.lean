module

public import MA4N1.Sylow1
public import MA4N1.Sylow2
public import MA4N1.Sylow3
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Corollaries

Corollaries proved using Sylow's Theorems.
-/

@[expose] public section

namespace MA4N1

section

variable (p : ℕ)
variable (hp : Nat.Prime p)
variable (G : Type*) [Finite G] [Group G]

open scoped Pointwise

/-- Corollary 3.8 i) in the MA3K4 notes, stating that `|Syl_p(G)| = |G : N_G(P)|`, where
    `P ∈ Syl_p(G)`. -/
theorem card_syl_p_G_equals_index_N_G_P_in_G
  (P : SylowPSubgroup p hp G)
  (hP : P ∈ syl p hp G) :
  (syl p hp G).ncard = (Subgroup.normalizer (P : Set G)).index := by
    calc
      (syl p hp G).ncard = (MulAction.orbit (ConjAct G) (P : Subgroup G)).ncard :=
    sorry

/-  Corollary 3.8 ii) in the MA3K4 notes
    This states that |Syl_p(G)| divides |G| / |G|_p.
-/
theorem card_syl_p_G_dvd_G_over_max_p_divisor :
  (syl p hp G).ncard ∣ Nat.card G / (maxPDivisor p hp G) := by
  sorry

/-  Corollary 3.8 iii) in the MA3K4 notes
    This states that P is normal in G iff |Syl_p(G)| = 1, where P ∈ Syl_p(G).
-/
theorem sylow_subgroup_normal_iff_card_syl_p_G_eq_1
  (P : SylowPSubgroup p hp G) :
  P.Normal ↔ (syl p hp G).ncard = 1 := by
  sorry

/-  LEAN definition of F_p(G) in the MA3K4 notes. This is meant to be the set of
    all elements of G with order being a positive power of p.
-/
def F
  (p : ℕ)
  (_hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] :
  Set G := {g | g ≠ 1 ∧ ∃ n : ℕ, orderOf g = p ^ n}

/-  This is not stated in the MA3K4 notes, but is a theorem/result we thought would be useful to
    have anyways. This is stating that |F_p(G)| < ∞, which allows us to permit using Nat.card for
    cardinality results without worrying about the infinite case.
-/
theorem card_F_finite :
  (F p hp G).encard ≠ ⊤ := by
  sorry

/-  Corollary 3.9 i) in the MA3K4 notes
    This states that F_p(G) is equal to the union of all groups in Syl_p(G), with the identity
    element removed.
-/
theorem F_eq_union_Sylow :
  F p hp G = ⋃ P ∈ (syl p hp G), {p : G | p ∈ (P : Set G) ∧ p ≠ 1} := by
  sorry

/-  Corollary 3.9 ii) inequality in the MA3K4 notes
    This states that |F_p(G)| ≥ |G|_p - 1. Since |G|_p by our definition is at most equal to p^0 = 1
    we don't have to worry about minus sign since it must be at least 0, which is a natural number.
-/
theorem card_F_geq_G_p_minus_one :
  (F p hp G).ncard ≥ (maxPDivisor p hp G) - 1 := by
  sorry

/-  Corollary 3.9 ii) equality in the MA3K4 notes
    This is the second half of the statement in the notes, which states that |F_p(G)| = |G|_p - 1
    iff |Syl_p(G)| = 1 (i.e. G has a normal Sylow p-subgroup, as per Corollary 3.8).
-/
theorem card_F_eq_G_p_minus_one_iff_syl_p_G_eq_1
  (hq : (syl p hp G).ncard = 1) :
  (F p hp G).ncard = (maxPDivisor p hp G) - 1 := by
  sorry

/-  Corollary 3.9 iii) in the MA3K4 notes
    This states that if |G|_p = p, then we have |F_p(G)| = (p - 1) · |Syl_p(G)|.
-/
theorem card_f_eq_syl_p_G_mult_p_minus_one_if_maxPDivisor_eq_p
  (hq : maxPDivisor p hp G = p) :
  (F p hp G).ncard = (syl p hp G).ncard * (p - 1) := by
  sorry

end

/-  Corollary of Sylow - all groups with order pq are cyclic, where we have p, q being prime and
    the additional condition that p does not divide (q-1) (where WLOG we have p < q).
-/
theorem groups_of_order_pq_are_cyclic
  (p q : ℕ)
  (hprime : p.Prime ∧ q.Prime)
  (horder : p < q)
  (hdiv : ¬ (p ∣ (q-1)))
  (G : Type*) [Finite G] [Group G]
  (horder : Nat.card G = p * q) :
  IsCyclic G := by
  sorry

/-  Corollary of Sylow that can be proved using S_n
-/
theorem wilson_theorem
  (p : ℕ)
  (hp : p.Prime) :
  Nat.ModEq p ((p-1).factorial) 1 := by
  sorry

/-  Corollary of Sylow - all groups have an element of prime order
-/
theorem cauchy_theorem
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Group G] [Finite G]
  (horder : p ∣ Nat.card G) :
  ∃ g : G, orderOf g = p := by
  sorry

/-  The following are explicit examples of "Sylow's Game", which involves proving that groups of a
    certain order are not simple, or that specific groups are simple.
-/

/-  Groups of order 20, 56, 36 are not simple
-/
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

/-  Theorem 3.12 in the MA3K4 notes
    This states that for n ≥ 5, the group A_n is simple.
-/
theorem alternating_simple_for_n_geq_5
  (n : ℕ)
  (hn : n ≥ 5) :
  IsSimpleGroup (alternatingGroup (Fin n)) := by
  sorry



end MA4N1
