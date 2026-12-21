import MA4N1.Lemmas
import MA4N1.Sylow1

/-!
# Sylow's Third Theorem

Sylow's Third Theorem
-/
namespace MA4N1

theorem sylow_three
  (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p)
  (H : PSubgroup p hp G) :
  ∃ (P : SylowPSubgroup p hp G), ((H : Subgroup G) ≤ (P : Subgroup G)) := by
    choose P' _ using sylow1 G p hp

    have lem := exists_sylow_subgroup_eq_comap_conj p hp G H P'
    choose g Q hQ using lem

    have eq_H_Q : (H.toSubgroup) = Q.map H.subtype := by

      let H' := (⊤ : Subgroup H)
      -- have hH2 : Nat.card H'.carrier = maxPDivisor p hp H := by
      --   rw [← Psubgroup_card_eq_maxPDivisor H]
      --   exact Nat.card_congr Subgroup.topEquiv.toEquiv

      have sylow_subgroup_is_H (K : SylowPSubgroup p hp H) : K.toSubgroup = H' := by
        have card_H : ∃ (k : ℕ), Nat.card H = p^k := by
          choose n hn using H.pOrder
          use n
          exact hn

        choose k hk using card_H

        have card_K : Nat.card K = Nat.card H.toSubgroup := by
          have : Nat.card K = Nat.card K.carrier := by rfl
          rw [this, K.maximal_pOrder, ← Psubgroup_card_eq_maxPDivisor H]

        exact Subgroup.eq_top_of_card_eq K.toSubgroup card_K

      rw [sylow_subgroup_is_H Q, Subgroup.map_top, Subgroup.range_subtype]

    -- TODO: simplify this process
    let P'' := conj g P'
    have hP2 : Nat.card P''.carrier = maxPDivisor p hp G := by sorry
    let P := SylowPSubgroup.fromSubgroup p hp G P'' hP2

    have hP : (H : Subgroup G) ≤ (P : Subgroup G) := by
      rw [eq_H_Q, hQ]
      exact Subgroup.map_comap_le H.subtype P''
    use P

end MA4N1
