module

public import MA4N1.Defs
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow

/-!
# Consistency checks

Some consistency checks between our definitions and those in Mathlib.
-/

@[expose] public section

namespace MA4N1_consistency

variable (p : ℕ)
variable (hp : p.Prime)
variable (G : Type*) [Finite G] [Group G]

/-  Showing that our definition of a `p`-subgroup is equivalent to the Mathlib one-/
theorem IsPGroup_if_PSubgroup
  (P : MA4N1.PSubgroup p hp G) :
  IsPGroup p P.toSubgroup := by
  obtain ⟨_, hn⟩ := P.pOrder
  exact IsPGroup.of_card hn

-- theorem PSubgroup_if_IsPGroup
--   (H : Subgroup G)
--   (hq : IsPGroup p H) :
--   ∃ (n : ℕ), Nat.card H = p ^ n
--   := by
--   sorry

def PSubgroup.fromIsPGroup
  (H : Subgroup G)
  (hq : IsPGroup p H) :
  MA4N1.PSubgroup p hp G := by
  have _ : Fact (p.Prime) := ⟨hp⟩
  have order : ∃ n : ℕ, Nat.card H = p^n := hq.exists_card_eq
  exact  {
      carrier := H.carrier
      mul_mem' := H.mul_mem'
      one_mem' := H.one_mem'
      inv_mem' := H.inv_mem'
      pOrder := order
    }

/-  Showing that our definition of a Sylow `p`-subgroup is equivalent to the Mathlib one-/
theorem Sylow_if_SylowPSubgroup
  (S : MA4N1.SylowPSubgroup p hp G) :
  (∃ P : Sylow p G, P.toSubgroup = S) := by
  have _ : Fact p.Prime := ⟨hp⟩
  /- Sylow.ofCard just a constructor of Sylow p groups, given a subgroup with correct cardinality.

  Basically are constructing an object P of the correct type, and then doing separate proofs of:
   - showing that S has the right cardinality (follows from our definition)
   - showing that P and S are actually the same subgroup
  -/
  refine ⟨Sylow.ofCard S.toSubgroup ?_, ?_⟩
  · exact S.maximal_pOrder
  · rfl

theorem SylowPSubgroup_if_Sylow
  (S : Sylow p G) :
  (∃ P : MA4N1.SylowPSubgroup p hp G, P.toSubgroup = S) := by
  have _ : Fact p.Prime := ⟨hp⟩
  let P : MA4N1.PSubgroup p hp G := by
    exact PSubgroup.fromIsPGroup p hp G S.toSubgroup (Sylow.isPGroup' S)
  have hcard : P.carrier.ncard = MA4N1.maxPDivisor p hp G := by
    change Nat.card S.toSubgroup = MA4N1.maxPDivisor p hp G
    exact Sylow.card_eq_multiplicity S
  refine ⟨MA4N1.SylowPSubgroup.fromPSubgroup p hp G P hcard, ?_⟩
  rfl

end MA4N1_consistency
