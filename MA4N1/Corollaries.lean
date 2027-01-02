module

public import MA4N1.Sylow1
public import MA4N1.Sylow2
public import MA4N1.Sylow3
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.GroupAction.Quotient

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

-- useful for spotting errors when dealing with both `G` and `ConjAct G`
set_option linter.tacticCheckInstances true

/-- Corollary 3.8 i) in the MA3K4 notes, stating that `|Syl_p(G)| = |G : N_G(P)|`, where
    `P ∈ Syl_p(G)`. -/
theorem card_syl_p_G_equals_index_normalizer_P_in_G
  (P : SylowPSubgroup p hp G) :
  (syl p hp G).ncard = (Subgroup.normalizer (P : Set G)).index := by
    -- much of the difficulty in this proof comes from fiddly type issues
    calc
      /- handle type difference between `Set (SylowPSubgroup p hp G)` (in theorem statement)
         and `Set (Subgroup G)`  (required for `syl_eq_orb`) -/
      _ = (syl p hp G : Set (Subgroup G)).ncard := by
        refine Eq.symm (Set.ncard_image_of_injective (syl p hp G) ?_)
        intro X Y h
        apply SylowPSubgroup.ext
        exact congrArg (fun S => S.carrier) h

      -- equality between `syl_p G` and `Orb_G P` coming as a corollary of Sylow 2
      _ = (MulAction.orbit (ConjAct G) (P : Subgroup G)).ncard := by rw [syl_eq_orb G p hp P]

      /- equality between cardinality of orbit and index of stabiliser following from
         Orbit-Stabiliser Theorem -/
      _ = (MulAction.stabilizer (ConjAct G) (P : Subgroup G)).index := by
        exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) (P : Subgroup G))

      /- equality between stabiliser under conjugation action of `G` on its subgroups and normaliser
         of `P` in `G` by definition of the normaliser, made tricky due to the presence of both `G`
         and `ConjAct G` which requires careful handling -/
      _ = (Subgroup.normalizer (((P : Subgroup G).map
            ConjAct.toConjAct.toMonoidHom : Subgroup (ConjAct G)) : Set (ConjAct G))).index := by
        refine congrArg (Subgroup.index) ?_
        ext g
        rw [/- the first three rewrites form the bulk of this `calc` step, replacing the stabiliser
               in the context of the action with the normaliser -/
            MulAction.mem_stabilizer_iff,
            ← ConjAct.toConjAct_ofConjAct g,
            Subgroup.conjAct_pointwise_smul_iff,

            ← Subgroup.map_normalizer_eq_of_bijective (P : Subgroup G) ConjAct.toConjAct.bijective,
            Subgroup.mem_map -- this rewrite can be removed but makes the following `exact` clearer
        ]
        exact Iff.symm exists_eq_right

      /- equality of the index of the normaliser as a subgroup of `G` and as a subgroup of
         `ConjAct G` by isomorphism between them -/
      _ = _ := by
        rw [← Subgroup.map_normalizer_eq_of_bijective (P : Subgroup G) ConjAct.toConjAct.bijective]
        exact Subgroup.index_map_equiv (Subgroup.normalizer ((P : Subgroup G) : Set G))
          ConjAct.toConjAct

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
