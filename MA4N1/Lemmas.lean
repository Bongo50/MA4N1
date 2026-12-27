import MA4N1.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Lucas
/-!
# Lemmas

Lemmas required to prove Sylow's Theorems.
-/
namespace MA4N1

section ActionsAndOrbits

variable (G X : Type*) [Group G] [MulAction G X] [Finite G] [Finite X]

/-  Proposition 2.16 i) in the MA3K4 notes-/
omit [Finite X] [Finite G] in
theorem action_quotient_isomorphic_to_range :
    Nonempty (
        G ⧸ (MulAction.toPermHom G X).ker ≃* (MulAction.toPermHom G X).range
    ) := by
    exact Nonempty.intro (QuotientGroup.quotientKerEquivRange (MulAction.toPermHom G X))

/-  Proposition 2.16 i) in the MA3K4 notes, finiteness result-/
omit [Finite G] in
theorem action_index_dvd_factorial :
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
omit [Finite X] [Finite G] in
theorem action_kernel_normal :
    (MulAction.toPermHom G X).ker.Normal := by
    exact MonoidHom.normal_ker (MulAction.toPermHom G X)

/-  Proposition 2.18 i) in the MA3K4 notes-/
omit [Finite X] [Finite G] in
theorem stabiliser_is_subgroup :
    ∀ x : X, MulAction.stabilizer G x ≤ ⊤ := by
    intro x
    exact le_top

/-  Proposition 2.18 ii) in the MA3K4 notes-/
omit [Finite X] [Finite G] in
theorem intersection_stabilisers_eq_ker_toPermHom :
    (⨅ x: X, MulAction.stabilizer G x) = (MulAction.toPermHom G X).ker := by
  ext g
  constructor
  · exact fun h => by
      rw [MonoidHom.mem_ker]
      ext x
      exact (Subgroup.mem_iInf.mp h x)
  · exact fun h => by
      apply Subgroup.mem_iInf.mpr
      intro x
      rw [MulAction.mem_stabilizer_iff]
      have hx := congrArg (fun f : Equiv.Perm X => f x) h
      exact hx

/-  Theorem 2.19 in the MA3K4 notes-/
omit [Finite X] [Finite G] in
theorem orbit_stabiliser
    (x : X) :
    Nat.card G = Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) := by
    let stab := MulAction.stabilizer G x
    calc
        Nat.card G = Nat.card (G ⧸ stab) * Nat.card stab := by
            exact Subgroup.card_eq_card_quotient_mul_card_subgroup stab
        Nat.card (G ⧸ stab) * Nat.card stab = Nat.card (MulAction.orbit G x) * Nat.card stab := by
            rw [← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)]

/-  Corollary 2.22 i) in the MA3K4 notes-/
omit [Finite X] [Finite G] in
theorem orbit_eq_or_disjoint
    (x y : X) :
    (MulAction.orbit G x = MulAction.orbit G y) ∨
        Disjoint (MulAction.orbit G x) (MulAction.orbit G y) := by
    by_cases h : Disjoint (MulAction.orbit G x) (MulAction.orbit G y)
    · case pos =>
        exact Or.inr h
    · case neg =>
        rw [Set.disjoint_left] at h
        push Not at h
        obtain ⟨z, hxz, hyz⟩ := h
        obtain ⟨g_1, hg_1⟩ := MulAction.mem_orbit_iff.mp hxz
        obtain ⟨g_2, hg_2⟩ := MulAction.mem_orbit_iff.mp hyz
        refine Or.inl ?_
        ext w
        constructor
        · exact fun hw => by
            obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hw
            apply MulAction.mem_orbit_iff.mpr
            refine ⟨a * (g_1⁻¹ * g_2), ?_⟩
            rw [mul_smul, mul_smul, hg_2, ← hg_1, inv_smul_smul]
            exact ha
        · exact fun hw => by
            obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hw
            apply MulAction.mem_orbit_iff.mpr
            refine ⟨a * (g_2⁻¹ * g_1), ?_⟩
            rw [mul_smul, mul_smul, hg_1, ← hg_2, inv_smul_smul]
            exact ha

/-  Corollary 2.22 ii) in the MA3K4 notes-/
omit [Finite X] [Finite G] in
theorem union_orbit_eq_group :
    (⋃ x : X, MulAction.orbit G x) = Set.univ := by
    ext y
    constructor
    · exact fun _ => by
        exact Set.mem_univ y
    · exact fun hw => by
        apply Set.mem_iUnion.mpr
        refine ⟨y, ?_⟩
        exact ⟨1, one_smul G y⟩

/-  Corollary 2.22 iii) in the MA3K4 notes-/
omit [Finite X] in
theorem card_orbit_dvd_card_group
    (x : X) :
    Nat.card (MulAction.orbit G x) ∣ Nat.card G := by
    let orb := MulAction.orbit G x
    calc
        Nat.card orb ∣ Nat.card orb * Nat.card (MulAction.stabilizer G x) := by
            exact Nat.dvd_mul_right (Nat.card orb) (Nat.card (MulAction.stabilizer G x))
        Nat.card orb * Nat.card (MulAction.stabilizer G x) = Nat.card G := by
            exact Eq.symm (orbit_stabiliser G X x)

end ActionsAndOrbits

section NumberTheory

variable (p : ℕ)
variable (hp : Nat.Prime p)

include hp

/-  Lemma 3.4 i) in the MA3K4 notes-/
theorem prime_dvd_choose_of_lt :
    ∀ i : ℕ, (1 ≤ i ∧ i ≤ p - 1) → (p ∣ Nat.choose p i) := by
        intro i hi
        have hi_lt : i < p := by omega
        have hpi_lt : p - i < p := by omega
        have hfact : Nat.choose p i * Nat.factorial i * Nat.factorial (p-i) = Nat.factorial p :=  by
            exact Nat.choose_mul_factorial_mul_factorial (by omega)
        have hdiv : p ∣ Nat.choose p i * Nat.factorial i * Nat.factorial (p-i) := by
            calc
                p ∣ Nat.factorial p := by
                    refine Nat.dvd_factorial ?_ ?_
                    · exact Nat.zero_lt_of_lt hi_lt
                    · exact Nat.le_refl p
                Nat.factorial p = Nat.choose p i * Nat.factorial i * Nat.factorial (p-i) := by
                    exact Eq.symm (hfact)
        have hfact_div : ∀ n : ℕ, n < p → ¬ p ∣ Nat.factorial n := by
            intro n hn div
            have hle : p ≤ n := (Nat.Prime.dvd_factorial hp).mp div
            omega
        cases hp.dvd_mul.mp hdiv with
        | inl hleft =>
            cases hp.dvd_mul.mp hleft with
            | inl hchoose =>
                exact hchoose
            | inr hleft =>
                exact False.elim (hfact_div i hi_lt hleft)
        | inr hright =>
            exact False.elim (hfact_div (p-i) hpi_lt hright)

/-  Lemma 3.4 ii) in the MA3K4 notes-/
theorem choose_prime_pow_mul_modEq
    (n m : ℕ)
    (_ : Nat.Coprime m p) :
    Nat.ModEq p (Nat.choose (p^n * m) (p^n)) m := by
        have _ : Fact (Nat.Prime p) := ⟨hp⟩
        simpa using
            Choose.choose_pow_mul_pow_mul_modEq_choose_nat (k := n) (a := m) (b := 1) (p := p)

end NumberTheory

section SylowBasicTheory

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

end SylowBasicTheory

end MA4N1
