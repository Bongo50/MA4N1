import MA4N1.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
/-!
# Lemmas

Lemmas required to prove Sylow's Theorems.
-/
namespace MA4N1

section

variable (G X : Type*) [Group G] [MulAction G X] [Finite G] [Finite X]

/-  Proposition 2.16 i) in the MA3K4 notes-/
omit [Finite X] [Finite G] in theorem action_quotient_isomorphic_to_range :
    Nonempty (
        G ⧸ (MulAction.toPermHom G X).ker ≃* (MulAction.toPermHom G X).range
    ) := by
    exact Nonempty.intro (QuotientGroup.quotientKerEquivRange (MulAction.toPermHom G X))

/-  Proposition 2.16 i) in the MA3K4 notes, finiteness result-/
omit [Finite G] in theorem action_index_dvd_factorial :
    Nat.card (G ⧸ (MulAction.toPermHom G X).ker) ∣ Nat.factorial (Nat.card X) := by
    classical
    let _ : Fintype X := Fintype.ofFinite X
    let f := QuotientGroup.quotientKerEquivRange (MulAction.toPermHom G X)
    rw [Nat.card_congr f.toEquiv]
    calc
        Nat.card (MulAction.toPermHom G X).range ∣ Nat.card (Equiv.Perm X) := by
            exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G X).range
        Nat.card (Equiv.Perm X) = Nat.factorial (Nat.card X) := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_perm

/-  Proposition 2.16 ii) in the MA3K4 notes-/
theorem action_kernel_normal :
    (MulAction.toPermHom G X).ker.Normal := by
    sorry

/-  Proposition 2.18 i) in the MA3K4 notes-/
theorem stabiliser_is_subgroup :
    ∀ x : X, MulAction.stabilizer G x ≤ ⊤ := by
    sorry

/-  Proposition 2.18 ii) in the MA3K4 notes-/
theorem intersection_stabilisers_eq_ker_toPermHom :
    (⨅ x: X, MulAction.stabilizer G x) = (MulAction.toPermHom G X).ker := by
    sorry

/-  Theorem 2.19 in the MA3K4 notes-/
theorem orbit_stabiliser
    (x : X) :
    Nat.card G = Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) := by
    sorry

/-  Corollary 2.22 i) in the MA3K4 notes-/
theorem orbit_eq_or_disjoint
    (x y : X) :
    (MulAction.orbit G x = MulAction.orbit G y) ∨
        Disjoint (MulAction.orbit G x) (MulAction.orbit G y) := by
    sorry

/-  Corollary 2.22 ii) in the MA3K4 notes-/
theorem union_orbit_eq_group :
    (⋃ x : X, MulAction.orbit G x) = Set.univ := by
    sorry

/-  Corollary 2.22 iii) in the MA3K4 notes-/
theorem card_orbit_dvd_card_group
    (x : X) :
    Nat.card (MulAction.orbit G x) ∣ Nat.card G := by
    sorry

end

section

variable (p : ℕ)
variable (hp : Nat.Prime p)

/-  Lemma 3.4 i) in the MA3K4 notes-/
theorem prime_dvd_choose_of_lt :
    ∀ i : ℕ, (1 ≤ i ∧  i≤ (p : ℕ) - 1 ) → ((p : ℕ) ∣ Nat.choose (p : ℕ) i) := by
    sorry

/-  Lemma 3.4 ii) in the MA3K4 notes-/
theorem choose_prime_pow_mul_modEq
    (n m : ℕ)
    (hcop : Nat.Coprime m p) :
    Nat.ModEq (p : ℕ)
        (Nat.choose ((p : ℕ)^n * m) ((p : ℕ)^n)) m := by
    sorry

end

section

variable (p : ℕ)
variable (hp : Nat.Prime p)
variable (G : Type*) [Finite G] [Group G]

/-  Proposition 3.6
    For a finite group `G`, a subgoup `H`, and a Sylow `p`-subgroup of `G`,
    we find that for some `g∈G` we have `H ∩ gPg⁻¹` is a Sylow `p`-subgroup of `H`-/
theorem exists_sylow_subgroup_eq_comap_conj
    (H : Subgroup G)
    (P : SylowPSubgroup p hp G) :
    ∃ g : G, ∃ Q : SylowPSubgroup p hp H,
        (Q : Subgroup H) =
            Subgroup.comap H.subtype (conj g (P : Subgroup G)) := by
    sorry

theorem syl_p_G_finite :
    Set.encard (syl p hp G) ≠ ⊤ := by
    sorry

end

end MA4N1
