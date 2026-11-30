import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow

/-!
# Definitions

Definitions required to state Sylow's Theorems.

All definitions are specialized to finite groups.
-/

namespace MA4N1

assert_not_exists MA4N1

/-- For a group `G` and a prime `p`, the value of `|G|_p` -/
noncomputable def maxPDivisor
  (p : ℕ)
  (_hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] : ℕ :=
  p ^ ((Nat.card G).factorization p)



/-- For `p` prime, a `p`-subgroup of a group `G` is a subgroup of order `p^n` for some `n` -/
structure PSubgroup
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] extends Subgroup G where
  /-- The subgroup's order is a power of `p` -/
  pOrder : ∃ (n : ℕ), Nat.card carrier = p^n

instance
  (G : Type*) [Group G] [Finite G]
  {p : ℕ}
  (hp : Nat.Prime p)
  : CoeSort (PSubgroup p hp G) (Subgroup G) where
    coe H := H.toSubgroup



/-- For `p` prime, a Sylow `p`-subgroup of a group `G` is a subgroup of order `maxPDivisor p G` -/
structure SylowPSubgroup
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] extends PSubgroup p hp G where
  /-- The subgroup's order is the maximal power of `p` dividing `G` -/
  maximal_pOrder : Nat.card carrier = maxPDivisor p hp G

instance
  (G : Type*) [Group G] [Finite G]
  {p : ℕ}
  (hp : Nat.Prime p)
  : CoeSort (SylowPSubgroup p hp G) (Subgroup G) where
    coe P := P.toSubgroup



/-- For a group `G` and a prime `p`, `syl p hp G` is the set of all Sylow `p`-subgroups of `G` -/
def syl
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] :
  Set (SylowPSubgroup p hp G) :=  Set.univ

section

variable (p : ℕ)
variable (hp : Nat.Prime p)
variable (G : Type*) [Finite G] [Group G]

/-  Showing that our definition of a `p`-subgroup is equivalent to the Mathlib one-/
theorem IsPGroup_if_PSubgroup
  (P : PSubgroup p hp G) :
  IsPGroup p P := by
  sorry

theorem PSubgroup_if_IsPGroup
  (H : Subgroup G)
  (hq : IsPGroup p H) :
  ∃ (n : ℕ), Nat.card H = p ^ n := by
  sorry

/-  Showing that our definition of a Sylow `p`-subgroup is equivalent to the Mathlib one-/
theorem SylowPSubgroup_if_Sylow
  (S : Sylow p G) :
  Nat.card S = maxPDivisor p hp G := by
  sorry

theorem Sylow_is_SylowPSubgroup
  (S : SylowPSubgroup p hp G) :
  Maximal
    (fun Q : Subgroup G => IsPGroup p Q)
    S.toSubgroup := by
  sorry

end

end MA4N1
