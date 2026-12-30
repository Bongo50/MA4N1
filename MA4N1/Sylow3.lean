module

public import MA4N1.Sylow1

/-!
# Sylow's Third Theorem

Sylow's Third Theorem
-/

@[expose] public section

namespace MA4N1

/-- Sylow's third theorem: for a finite group `G` and a prime `p`, any `p`-subgroup of G is a
    subgroup of a Sylow `p`-Subgroup of `G` -/
theorem sylow_three
  (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p)
  (H : PSubgroup p hp G) :
  ∃ (P : SylowPSubgroup p hp G), ((H : Subgroup G) ≤ (P : Subgroup G)) := by
    -- use Sylow 1 to get an initial Sylow `p`-subgroup of `G`
    choose P' _ using sylow_one G p hp
    -- use the key lemma to obtain `Q = H ∩ gPg⁻¹`, a Sylow `p`-subgroup of `H`
    have lem := exists_sylow_subgroup_eq_comap_conj p hp G H P'
    choose g Q hQ using lem
    /- show that `H = Q` (when they're both considered as subgroups of `G`) by showing that the only
       `p`-subgroup of `H` is `H` -/
    have eq_H_Q : (H.toSubgroup) = Q.map H.subtype := by
      /- show that, given a Sylow `p`-subgroup of `H`, `K`, that `K = H` (when both `K` and `H` are
         treated as subgroups of `H`) -/
      have sylow_subgroup_is_H (K : SylowPSubgroup p hp H) : K.toSubgroup = ⊤ := by
        -- show that the card of K is equal to the card of H
        have card_K_eq_card_H : Nat.card K = Nat.card H.toSubgroup := by
          have : Nat.card K = Nat.card K.carrier := by rfl
          rw [this, K.maximal_pOrder, ← Psubgroup_card_eq_maxPDivisor H]
        exact Subgroup.eq_top_of_card_eq K.toSubgroup card_K_eq_card_H
      rw [sylow_subgroup_is_H Q, Subgroup.map_top, Subgroup.range_subtype]
    -- define `P' = conj g P' = gP'g⁻¹` as a Sylow `p`-subgroup of `G`
    let P := SylowPSubgroup.fromConjugate p hp G P' g
    -- `P` is the required Sylow `p`-subgroup, so use it
    use P
    /- finish by showing that `H` is a subgroup of `P` (when they're both considered as subgroups of
       `G`) -/
    rw [eq_H_Q, hQ]
    exact Subgroup.map_comap_le H.subtype P

end MA4N1
