import MA4N1.Defs
import MA4N1.Sylow4
import Mathlib.Algebra.Group.ModEq
--import Mathlib.Tactic

/-!
# Sylow's 1st Theorem

Formalisation of Sylow's 1st theorem;
for a finite group `G` and prime `p`, then `G` has a Sylow `p`-subgroup
-/
namespace Sylow
assert_not_exists Sylow

/-- For a finite group `G` and prime `p`, then `0 < Nat.card (syl p hp G)`-/
theorem sylow1 (G : Type*) [Finite G] [Group G] (p : ℕ) (hp : Nat.Prime p)
        : 0 < Nat.card (syl p hp G) := by
        let n := Nat.card (syl p hp G)
        have hhp : 1 < p := by exact Nat.Prime.one_lt hp
        have sylow : n ≡ 1 [MOD p] := by exact sylow4 G p hp
        have hn : 0 < n := by
          by_contra h
          have : n = 0 := Nat.eq_zero_of_not_pos h
          have : n ≡ 0 [MOD p] := by exact Nat.ModEq.symm (Nat.ModEq.of_mul_right p (congrFun (congrArg HMod.hMod (id (Eq.symm this))) (p * p)))
          have : 1 ≡ 0 [MOD p] := by exact Nat.ModEq.symm (Nat.ModEq.trans (id (Nat.ModEq.symm this)) sylow)
          rw [Nat.modEq_zero_iff_dvd] at this
          have hhhp : p ≤ 1 := by exact (Nat.Prime.dvd_factorial hp).mp this
          clear * - hhp hhhp
          omega
        exact hn
        done

end Sylow

namespace MA4N1

theorem sylow_one
  (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p) :
  Set.encard (syl p hp G) ≥ 1 := by
    sorry
    done

end MA4N1
