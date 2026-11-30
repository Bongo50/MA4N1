import MA4N1.Lemmas

/-!
# Sylow's First Theorem

Sylow's First Theorem
-/
namespace MA4N1

theorem sylow_one
  (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p) :
  Set.encard (syl p hp G) ≥ 1 := by
    sorry
    done

end MA4N1
