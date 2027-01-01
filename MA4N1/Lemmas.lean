module

public import MA4N1.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Order.Filter.Basic

/-!
# Lemmas

Lemmas required to prove Sylow's Theorems.
-/

@[expose] public section

namespace MA4N1

section ActionsAndOrbits

variable {G X : Type*} [Group G] [MulAction G X] [Finite X]

/-  Proposition 2.16 i) in the MA3K4 notes
    This states that the group G ⧸ ker (G, X, ·) is isomorphic to a certain subgroup of Sym(X), the
    set of all bijections.

    Below is proof of a slightly different statement - here, I am showing that the set of
    isomorphisms between G ⧸ Ker (G, X, ·) and Im (G, X, ·) is non-empty. This is equivalent to at
    least one isomorphism existing, which is the same as both groups being isomorphic.

    Finally, it is trivially the case that Im (G, X, ·) is a subgroup of Sym(X).
-/
omit [Finite X] in
theorem action_quotient_isomorphic_to_range :
    Nonempty (
        G ⧸ (MulAction.toPermHom G X).ker ≃* (MulAction.toPermHom G X).range
    ) := by
    exact Nonempty.intro (QuotientGroup.quotientKerEquivRange (MulAction.toPermHom G X))

/-  Proposition 2.16 i) in the MA3K4 notes, finiteness result
    This states that the order of the group G ⧸ Ker (G, X, ·) divides |X|!.
-/
theorem action_index_dvd_factorial :
    Nat.card (G ⧸ (MulAction.toPermHom G X).ker) ∣ (Nat.card X).factorial := by
    classical
    let _ : Fintype X := Fintype.ofFinite X
    let f := QuotientGroup.quotientKerEquivRange (MulAction.toPermHom G X)
    rw [Nat.card_congr f.toEquiv]
    calc
        _ ∣ Nat.card (Equiv.Perm X) := by
            exact Subgroup.card_subgroup_dvd_card (MulAction.toPermHom G X).range
        _ = (Nat.card X).factorial := by
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            exact Fintype.card_perm

/-  Proposition 2.16 ii) in the MA3K4 notes
    This states that Ker (G, X, ·) is normal in Sym(X).
-/
omit [Finite X] in
theorem action_kernel_normal :
    (MulAction.toPermHom G X).ker.Normal := by
    exact MonoidHom.normal_ker (MulAction.toPermHom G X)

/-  Proposition 2.18 i) in the MA3K4 notes
    This states that the stabiliser of a group action Stab_G(x) is a subgroup of G for any x∈X.

    This proof follows from definitions due to how Mathlib defines Stab_G(x).
-/
omit [Finite X] in
theorem stabiliser_is_subgroup (x : X) :
    MulAction.stabilizer G x ≤ ⊤ := by
    exact le_top

/-  Proposition 2.18 ii) in the MA3K4 notes
    This states that the intersection of all the stabilisers is equal to Ker (G,X,·).
-/
omit [Finite X] in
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

/-  Theorem 2.19 in the MA3K4 notes
    This states that |G| = |Orb_G(x)| · |Stab_G(x)|, where x∈X.

    Finiteness of X is not necessary since the theorem only depends on a single element inside X.

    Finiteness of G is not necessary since G being infinite means that either Orb_G(x) or Stab_G(x)
    isn't finite. Hence, we have both sides being equal to 0 by definition.
-/
omit [Finite X] in
theorem orbit_stabiliser (x : X) :
    Nat.card G = Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) := by
    let stab := MulAction.stabilizer G x
    calc
        _ = Nat.card (G ⧸ stab) * Nat.card stab := by
            exact Subgroup.card_eq_card_quotient_mul_card_subgroup stab
        _ = Nat.card (MulAction.orbit G x) * Nat.card stab := by
            rw [← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)]

/-  Corollary 2.22 i) in the MA3K4 notes
    This states that any two orbits Orb_G(x) and Orb_G(y) are either equal, or must be disjoint.
-/
omit [Finite X] in
theorem orbit_eq_or_disjoint
    (G : Type*) [Group G] [MulAction G X]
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

/-  Corollary 2.22 ii) in the MA3K4 notes
    This states that the set {Orb_G(x) : x∈X} forms a partition of X.

    Below, we prove that the union of Orb_G(x) is equal to X. Then, using the above theorem that
    orbits are either equal or disjoint allows us to deduce this partition property.
-/
omit [Finite X] in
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

/-  Corollary 2.22 iii) in the MA3K4 notes
    This states that |Orb_G(x)| divides |G|.

    Finiteness of X is not necessary since the theorem only depends on a single element inside X.
    X does not need to be non-empty either, since the theorem requires an element to be passed in
    and this cannot happen if X is the empty set.

    Finiteness of G is not necessary since G being infinite means that Nat.card G = 0, so the
    result trivially holds.
-/
omit [Finite X] in
theorem card_orbit_dvd_card_group
    (x : X) :
    Nat.card (MulAction.orbit G x) ∣ Nat.card G := by
    let orb := MulAction.orbit G x
    calc
        _ ∣ orb.ncard * Nat.card (MulAction.stabilizer G x) := by
            exact Nat.dvd_mul_right orb.ncard (Nat.card (MulAction.stabilizer G x))
        _ = Nat.card G := by
            exact (orbit_stabiliser x).symm

end ActionsAndOrbits

section NumberTheory

variable (p : ℕ)
variable (hp : Nat.Prime p)

include hp

/-  Lemma 3.4 i) in the MA3K4 notes
    This states that a prime p divides p choose i where 0 < i < p.
-/
theorem prime_dvd_choose_of_lt :
    ∀ i : ℕ, (1 ≤ i ∧ i ≤ p - 1) → (p ∣ p.choose i) := by
        intro i hi
        have hi_lt : i < p := by omega
        have hpi_lt : p - i < p := by omega
        have hfact : (p.choose i) * i.factorial * (p-i).factorial = p.factorial :=  by
            exact Nat.choose_mul_factorial_mul_factorial (by omega)
        have hdiv : p ∣ (p.choose i) * i.factorial * (p-i).factorial := by
            calc
                _ ∣ p.factorial := by
                    refine Nat.dvd_factorial ?_ ?_
                    · exact Nat.zero_lt_of_lt hi_lt
                    · exact Nat.le_refl p
                _ = p.choose i * i.factorial * (p-i).factorial := by
                    exact hfact.symm
        have hfact_div : ∀ n : ℕ, n < p → ¬ p ∣ n.factorial := by
            intro n hn div
            have hle : p ≤ n := (Nat.Prime.dvd_factorial hp).mp div
            omega
        cases hp.dvd_mul.mp hdiv with
        | inl hleft =>
            cases hp.dvd_mul.mp hleft with
            | inl hchoose =>
                exact hchoose
            | inr hleft =>
                exact (hfact_div i hi_lt hleft).elim
        | inr hright =>
            exact (hfact_div (p-i) hpi_lt hright).elim

/-  Lemma 3.4 ii) in the MA3K4 notes
    This states that p^n * m choose p^n is congruent to m (mod p) whenever p is prime and
    m and p are coprime.

    To prove this, we use a more general theorem from Nat.Choose.Lucas, which does not require the
    coprime assumption. However, we have elected to keep the coprime assumption in the theorem
    statement anyway to more closely match the MA3K4 notes.
-/
theorem choose_prime_pow_mul_modEq
    (n m : ℕ)
    (_ : m.Coprime p) :
    Nat.ModEq p ((p^n * m).choose (p^n)) m := by
        have _ : Fact (p.Prime) := ⟨hp⟩
        simpa using
            Choose.choose_pow_mul_pow_mul_modEq_choose_nat (k := n) (a := m) (b := 1) (p := p)

end NumberTheory

section SylowBasicTheory

/-  This is not stated in the MA3K4 notes, but is a theorem/result we thought would be useful to
    have anyways. This is stating that |Syl_p(G)| < ∞, which allows us to permit using Nat.card
    for cardinality results without worrying about the infinite case.

    We prove this by:
    [x] defining an injection from Syl_p(G) to the powerset of G
    [x] since G is finite, this powerset is also finite
    [x] deducing via the injection that Syl_p(G) is finite
-/
theorem syl_p_G_finite
    (p : ℕ)
    (hp : p.Prime)
    (G : Type*) [Finite G] [Group G] :
    (syl p hp G).encard ≠ ⊤ := by
        let f := fun H : SylowPSubgroup p hp G => (H.carrier : Set G)
        have h : Function.Injective f := by
            intro A B hab
            apply SylowPSubgroup.ext
            exact Filter.principal_eq_iff_eq.mp (congrArg Filter.principal hab)
        have I : Finite (SylowPSubgroup p hp G) := by
            exact Finite.of_injective f h
        refine Set.encard_ne_top_iff.mpr ?_
        exact Set.toFinite (syl p hp G)

/-  Proposition 3.6 in the MA3K4 notes
    For a finite group G, a subgoup H, and a Sylow p-subgroup of G, we find that for some g∈G we
    have H ∩ gPg⁻¹ is a Sylow p-subgroup of H.

    need to show:
    [x] h ∈ conj g P ↔ h • (g • P) = g • P
    [x] use this to show that Stab_H(xP) = H ∩ (x • P • x⁻¹)

    [x] |X| = |G : P|
    [x] since P is Sylow p-subgroup, p and |X| are coprime
    [-] choose/enumerate the distinct elements in X, x_1 • P, ⊡, x_n • P
    [-] show that |X| = ∑ |Orb_H(x_i • P)|
    [-] deduce via coprime that there must exist one orbit not divisible by p

    [ ] let Q = Stab_H(x_i • P) = H ∩ x_i • P • x_i⁻¹
    [ ] show Q is a p-subgroup
    [ ] show |H : Q| is not divisible by p
    [ ] deduce that Q is a Sylow p-subgroup of H
-/

open scoped Pointwise

/-  First result. Showing that h ∈ conj g P ↔ h • (g • P) = g • P.
-/
lemma mem_conj_iff_fixes_coset
    {G : Type*} [Finite G] [Group G]
    (h g : G)
    (P : Subgroup G) :
    h ∈ (conj g P) ↔ h • (g • (P : Set G)) = g • P := by
    rw [conj, Subgroup.mem_map]
    constructor
    · exact fun ⟨x, hx⟩ => by
        change x ∈ P ∧ g * x * g⁻¹ = h at hx
        rcases hx with ⟨hx, rfl⟩
        simp only [mul_smul]
        rw [inv_smul_smul, leftCoset_mem_leftCoset]
        exact hx
    · exact fun hy => by
        symm at hy
        rw [leftCoset_assoc, leftCoset_eq_iff, ← mul_assoc] at hy
        use g⁻¹ * h * g
        change g⁻¹ * h * g ∈ P ∧ g * (g⁻¹ * h * g) * g⁻¹ = h
        refine And.intro hy ?_
        rw [← mul_assoc, ← mul_assoc]
        simp

/-  Second result. Showing that Stab_H(xP) = H ∩ (x • P • x⁻¹).
-/
lemma stabiliser_eq_conj
    {G : Type*} [Finite G] [Group G]
    (g : G)
    (H P : Subgroup G) :
    { h : G | h ∈ H ∧
        h • (g • (P : Set G)) = g • (P : Set G)
    } = (H : Set G) ∩ (conj g P) := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
        constructor
        · exact fun ⟨h1, h2⟩ => by
            exact And.intro h1 ((mem_conj_iff_fixes_coset h g P).mpr h2)
        · exact fun ⟨h1, h2⟩ => by
            exact And.intro h1 ((mem_conj_iff_fixes_coset h g P).mp h2)

/-  Third result. Showing that |X| = |G : P|, which is defined as |G| / |P|.
    Here, I prove that |G| = |X| * |P|, and I will then use this to deduce ¬ p ∣ |X|.
-/
lemma card_X_eq_index
    {G : Type*} [Finite G] [Group G]
    {p : ℕ}
    {hp : p.Prime}
    (P : SylowPSubgroup p hp G) :
    Nat.card {g • (P : Set G) | g : G} * Nat.card P = Nat.card G := by
        have hX : {g • (P : Set G) | g : G} = MulAction.orbit G (P : Set G) := by rfl
        have hP : P = MulAction.stabilizer G (P : Set G) := by
            ext p
            constructor
            · exact fun h1 => by
                simp only [MulAction.mem_stabilizer_iff]
                have : (↑P : Set G) = (↑(P : Subgroup G) : Set G) := by rfl
                rw [this, leftCoset_mem_leftCoset]
                exact h1
            · exact fun h1 => by
                simp only [MulAction.mem_stabilizer_iff] at h1
                nth_rewrite 2 [← one_leftCoset (P : Set G)] at h1
                symm at h1
                have : (↑P : Set G) = (↑(P : Subgroup G) : Set G) := by rfl
                rw [this, leftCoset_eq_iff] at h1
                simp only [inv_one, one_mul] at h1
                exact h1
        calc
            _ = Nat.card (MulAction.orbit G (P : Set G)) * Nat.card P := by
                rw [hX]
            _ = Nat.card (MulAction.orbit G (P : Set G)) *
                Nat.card (MulAction.stabilizer G (P : Set G)) := by
                    have : ↥P = (↑↑P : Subgroup G) := by rfl
                    rw [this, hP]
            _ = Nat.card G := by
                apply Eq.symm (orbit_stabiliser (P : Set G))

/-  Preliminary definition, this will be used to verify whether a subset of X is a set of
    representatives for the group action on X.
-/
def OrbitsDisjoint
    (X : Type*)
    (G : Type*) [Group G] [MulAction G X]
    (R : Set X) : Prop :=
        ∀ x ∈ R, ∀ y ∈ R, x ≠ y → Disjoint (MulAction.orbit G x) (MulAction.orbit G y)

/-  Fourth result. Showing that for any group action, we can find a set of representatives
    such that all the orbits under the action are disjoint.
-/
lemma exists_orbit_representatives
    {X : Type*}
    {G : Type*} [Group G] [MulAction G X] :
    ∃ R : Set X,
      (∀ x : X, ∃ r ∈ R, r ∈ MulAction.orbit G x) ∧
      (∀ r₁ ∈ R, ∀ r₂ ∈ R,
        r₁ ∈ MulAction.orbit G r₂ → r₁ = r₂) := by
        classical

        let P : Set (Set X) := {R | OrbitsDisjoint X G R}

        have hchain :
            ∀ c ⊆ P,
                IsChain (· ⊆ ·) c →
                ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
            intro c hc htotal
            refine ⟨⋃₀ c, ?_, ?_⟩
            · exact fun x => by
                intro hx y hy hxy
                obtain ⟨A, hAc, hxA⟩ := Set.mem_sUnion.mp hx
                obtain ⟨B, hBc, hyB⟩ := Set.mem_sUnion.mp hy

                rcases htotal.total hAc hBc with hAB | hBA
                · exact Set.PairwiseDisjoint.disjoint_of_ne (hc hBc) (hAB hxA) hyB hxy
                · exact Set.PairwiseDisjoint.disjoint_of_ne (hc hAc) hxA (hBA hyB) hxy
            · exact fun s => by
                intro hs x hx
                exact Set.mem_sUnion_of_mem hx hs

        obtain ⟨R, hRmax⟩ := zorn_subset P hchain

        have hcoverage : ∀ x : X,
            ∃ r ∈ R, r ∈ MulAction.orbit G x := by
            intro x
            by_contra hx
            push Not at hx

            have hdisj : ∀ r ∈ R, Disjoint (MulAction.orbit G x) (MulAction.orbit G r) := by
                intro r hr
                cases orbit_eq_or_disjoint G x r with
                | inl heq =>
                    have hmem : r ∈ MulAction.orbit G r := by
                        exact MulAction.orbit_eq_iff.mp rfl
                    apply hx at hr
                    rw [heq] at hr
                    exact False.elim (hr hmem)
                | inr hd => exact hd

            have hinsert : insert x R ∈ P := by
                intro a ha b hb hab
                simp only [Set.mem_insert_iff] at ha hb
                cases ha with
                | inl hax =>
                    cases hb with
                    | inl hbx =>
                        rw [← hbx] at hax
                        exact False.elim (hab hax)
                    | inr hb =>
                        apply hdisj at hb
                        rw [hax]
                        exact hb
                | inr ha =>
                    cases hb with
                    | inl hbx =>
                        apply hdisj at ha
                        rw [hbx]
                        apply Disjoint.symm ha
                    | inr hb =>
                        apply hRmax.1 a ha b hb hab

            have hmax := hRmax.2 hinsert (by
                intro y hy
                exact Set.mem_insert_of_mem x hy
                )

            have hxR : x ∈ R := by
                exact Maximal.mem_of_prop_insert hRmax hinsert

            exact hx x hxR (by simp)

        refine ⟨R, hcoverage, ?_⟩
        intro r1 hr1 r2 hr2 hmem
        by_contra hne
        have hd := hRmax.1 r1 hr1 r2 hr2 hne
        apply Set.disjoint_right.mp hd at hmem
        have hr1_in_orbit : r1 ∈ MulAction.orbit G r1 := by
            exact MulAction.orbit_eq_iff.mp rfl

        exact (ne_self_iff_false r1).mp fun a ↦ hmem hr1_in_orbit

/-  Fifth result. Showing that the cardinality of X is equal to the sum of the cardinalities
    of the representative orbits
-/
lemma card_X_eq_sum_distinct_orbits
    {X : Type*} [Finite X]
    {G : Type*} [Group G] [MulAction G X]
    (R : Set X) [Fintype R]
    (hdistinct : OrbitsDisjoint X G R ∧ ∀ x : X, ∃ r ∈ R, r ∈ MulAction.orbit G x) :
    Nat.card X = ∑ r : R, Nat.card (MulAction.orbit G (r : X)) := by
    sorry

/-  Sixth result. Showing that if a prime does not divide the cardinality of the set X, then
    there exists an orbit that it does not divide the cardinality of.
-/
lemma exists_orbit_card_not_dvd
    {X : Type*} [Finite X]
    {G : Type*} [Group G] [MulAction G X]
    {p : ℕ}
    {hp : p.Prime}
    (hnotdvdX : ¬ p ∣ Nat.card X) :
    ∃ x : X, ¬ p ∣ Nat.card (MulAction.orbit G x) := by
  sorry

/-  This is the proof of the actual proposition.
-/
theorem exists_sylow_subgroup_eq_comap_conj
    (p : ℕ)
    (hp : p.Prime)
    (G : Type*) [Finite G] [Group G]
    (H : Subgroup G)
    (P : SylowPSubgroup p hp G) :
    ∃ g : G, ∃ Q : SylowPSubgroup p hp H,
        (Q : Subgroup H) =
            Subgroup.comap H.subtype (conj g (P : Subgroup G)) := by
        let X : Set (Set G) := {g • (P : Set G) | g : G}

        have hstab : ∀ x : G,
        (MulAction.stabilizer H (x • (P : Set G))).map H.subtype = (H : Set G) ∩ (conj x P) := by
            intro x
            ext h
            constructor
            · exact fun hh => by
                change ∃ a : H,
                    a ∈ MulAction.stabilizer H (x • (P : Set G)) ∧
                    a.val = h at hh
                obtain ⟨a, ha, rfl⟩ := hh
                constructor
                · exact a.property
                · exact (mem_conj_iff_fixes_coset a.val x P).mpr ha
            · exact fun hh => by
                change h ∈ H ∧ h ∈ conj x P at hh
                refine Exists.intro (Subtype.mk h hh.left) (And.intro ?_ rfl)
                exact (mem_conj_iff_fixes_coset h x P).mp hh.right

        have hnotdvd : ¬ p ∣ (Nat.card X) := by
            intro hdiv
            have hP : Nat.card P = p^((Nat.card G).factorization p) := P.maximal_pOrder

            have hdivG : p ^ (((Nat.card G).factorization p) + 1) ∣ Nat.card G := by
                calc
                    _ = p * p ^ ((Nat.card G).factorization p) := by
                        exact Nat.pow_succ'
                    _ ∣ Nat.card X * Nat.card P := by
                        apply Nat.mul_dvd_mul
                        · exact hdiv
                        · exact dvd_of_eq hP.symm
                    _ = Nat.card G := by
                        exact card_X_eq_index P

            have hGposcard : Nat.card G ≠ 0 := by
                exact Ne.symm (NeZero.ne' (Nat.card G))

            exact (Nat.pow_succ_factorization_not_dvd hGposcard hp) hdivG

        sorry

end SylowBasicTheory

end MA4N1
