import MA4N1.Lemmas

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
    have P' : SylowPSubgroup p hp G := by sorry -- Follows from Sylow 1

    have lem := exists_sylow_subgroup_eq_comap_conj p hp G H P'
    choose g Q hQ using lem

    have eq_H_Q : (H.toSubgroup) = Q.map H.subtype := by
      have Q_in_syl_H : Q ∈ syl p hp H := by sorry

      -- TODO: simplify this process
      let H' := (⊤ : Subgroup H)
      have hH1 : ∃ (n : ℕ), Nat.card H'.carrier = p ^ n := by sorry
      have hH2 :  Nat.card H'.carrier = maxPDivisor p hp H := by sorry
      have syl_H_is_only_H : syl p hp H = {SylowPSubgroup.fromSubgroup p hp H H' hH1 hH2} := by sorry

      sorry

    -- TODO: simplify this process
    let P'' := conj g P'
    have hP1 : ∃ (n : ℕ), Nat.card P''.carrier = p ^ n  := by sorry
    have hP2 : Nat.card P''.carrier = maxPDivisor p hp G := by sorry
    let P := SylowPSubgroup.fromSubgroup p hp G P'' hP1 hP2

    have hP : (H : Subgroup G) ≤ (P : Subgroup G) := by
      rewrite [eq_H_Q, hQ]
      exact Subgroup.map_comap_le H.subtype P''
    use P

end MA4N1
