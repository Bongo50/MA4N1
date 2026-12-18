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
      have Q_in_syl_H : Q ∈ syl p hp H := Set.mem_univ Q


      let H' := (⊤ : Subgroup H)
      have hH2 : Nat.card H'.carrier = maxPDivisor p hp H := by
        rewrite [← Psubgroup_card_eq_maxPDivisor H]
        exact Nat.card_congr Subgroup.topEquiv.toEquiv
      have syl_H_is_only_H : syl p hp H = {SylowPSubgroup.fromSubgroup p hp H H' hH2} := by sorry

      sorry

    -- TODO: simplify this process
    let P'' := conj g P'
    have hP2 : Nat.card P''.carrier = maxPDivisor p hp G := by sorry
    let P := SylowPSubgroup.fromSubgroup p hp G P'' hP2

    have hP : (H : Subgroup G) ≤ (P : Subgroup G) := by
      rewrite [eq_H_Q, hQ]
      exact Subgroup.map_comap_le H.subtype P''
    use P

end MA4N1
