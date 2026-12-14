import MA4N1.Lemmas

/-!
# Sylow's Second Theorem

Sylow's Third Theorem
-/
namespace MA4N1

def SubgroupsConjugate
  (G : Type*) [Group G]
  (H K : Subgroup G) :=
  (∃ g : G, K = H.map (MulAut.conj g).toMonoidHom)

theorem sylow_two
  (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p)
  (H K : SylowPSubgroup p hp G) :
  SubgroupsConjugate G H K:= by
    sorry

end MA4N1
