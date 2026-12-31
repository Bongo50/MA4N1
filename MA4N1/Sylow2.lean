module

public import MA4N1.Lemmas
public import Mathlib.Data.Set.Operations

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

section corollary
open scoped Pointwise

/-- Given a group `G`, a prime `p`, and any Sylow `p`-subgroup `P`, then `syl_p G = orb_G(P)` under
    the conjugation action of `G` on its subgroups. -/
theorem syl_eq_orb
  (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p)
  (P : SylowPSubgroup p hp G) :
  (syl p hp G) = MulAction.orbit (ConjAct G) (P : Subgroup G) := by
    set f := (PSubgroup.toSubgroup (p := p) (hp := hp) (G := G) ∘ SylowPSubgroup.toPSubgroup)
    ext H
    constructor
    · intro hH
      apply (Set.mem_image f (syl p hp G) H).mp at hH
      choose H' hH' using hH
      have : SubgroupsConjugate G P H' := sylow_two G p hp P H'
      choose g hg using this
      apply MulAction.mem_orbit_iff.mpr
      use g
      have : H = H'.toSubgroup := by
        rw [← hH'.2]
        rfl
      rw [this, hg]
      rfl
    · intro hH
      apply (Set.mem_image f (syl p hp G) H).mpr
      apply MulAction.mem_orbit_iff.mp at hH
      choose g hg using hH
      let H' := SylowPSubgroup.fromConjugate p hp G P g
      use H'
      constructor
      · exact Set.mem_univ H'
      · rw [← hg]
        rfl

end corollary

end MA4N1
