module

public import MA4N1.Lemmas

/-!
# Sylow's Second Theorem

Sylow's Third Theorem
-/

@[expose] public section

namespace MA4N1

theorem sylow_two
  (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p)
  (H K : SylowPSubgroup p hp G) :
  SubgroupsConjugate G H K:= by
    sorry

end MA4N1
