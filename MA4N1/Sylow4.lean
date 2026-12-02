import MA4N1.Defs
import MA4N1.Lemmas
import Mathlib.Data.Set.PowersetCard -- for the fact the number of k-subsets of a set of size n is choose n k
--import Mathlib.Data.Nat.Choose.Basic
--import Mathlib.SetTheory.Cardinal.Finite -- Fintype.card_eq_nat_card
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination -- for MulAction G (powersetCard α n) instance
import Mathlib.Algebra.Group.Action.Pointwise.Finset -- Finset.mulActionFinset


/-!
# Sylow's 4th Theorem

Formalisation Sylow's 4th theorem;
the number of Sylow `p`-subgroups of a finite group `G` is congruent to `1` modulo `p`.
Since we often apply this theorem when considering `|Syl_p(G)|`, we shall state it
equivalently as `|Syl_p(G)| = 1` mod `p`.
-/
namespace MA4N1
assert_not_exists Sylow
set_option linter.unusedTactic false
--set_option trace.Meta.synthInstance true
/-
TO DO:
Write |G| = p^n * m where gcd(p,m) = 1
Show |X| = m mod p `PROVEN`
G acts on X by left mult `IMPORTED`
Represent distinct orbits Orb_G(S_i) with reps s.t. 1 ∈ S_i ∀ i
corollary 2.22(ii) to show |X| is sum of orbits
p doesn't divide some orbit
list the r orbits that p doesn't divide
biject R' to R

Claim 1: for orbits that p doesn't divide, their stabiliser is just S_i (so its Sylow p-subgp)
  apply defn, 1 ∈ S_i, so g ∈ S_i and Stab ⊆ S_i
  Orb-Stab, p^n divides Stab, so |S_i| < |Stab|
Claim 2: r = |Syl|
  f(Orb_G(S_i)) = S_i well-defined
  inj: same S's have same orbit
  Surj: Stab(P) = P (1.23), since p doesn't divide orb, must be some Orb(s_i)
        so P = gS_i, so g⁻¹, g ∈ Sᵢ, so gSᵢ = Sᵢ
  bij means cards equal
Subbing into |X| = ∑ 1 to r of Orbs mod p, m = m|Syl| where m invertible mod p
-/

variable (G : Type*) [Finite G] [Group G]
/- In the proof we wish to use the left multiplication action of `G` on a set of subsets
   of `G` of the same size. This instance already exists in Mathlib for the specific types
   we use here. We do however have to explicitly tell Lean to use `Finset.mulActionFinset`,
   and this requires that we have `DecidableEq G`
   -/
noncomputable local instance : DecidableEq G := Classical.decEq G
noncomputable local instance : MulAction G (Finset G) := Finset.mulActionFinset

/-- For a prime `p` and finite group `G`, `|Syl_p(G)|` is congruent to `1` mod `p` -/
theorem sylow4 (p : ℕ) (hp : Nat.Prime p)
        : Nat.card (syl p hp G) ≡ 1 [MOD p] := by
        -- We first set up some variables
        let n := (Nat.card G).factorization p
        let Gp := maxPDivisor p hp G -- |G|ₚ
        let m := Nat.card G / Gp -- so that |G| = |G|ₚ * m
        /- We verify `|G| = pⁿ * m`-/
        have ordG : Nat.card G = p ^ n * m := by
          sorry
          done
          /- we write `|G|` like this to use the fact m and p are coprime later -/
        have hmp : Nat.Coprime m p := by
          sorry
          done

        /- The proof revolves around the the `|G|ₚ`-subsets of `G`, in particular
           we compute its cardinality mod p in two ways -/
        let X := Set.powersetCard G Gp


        -- The first way is the more direct, following from the number theory lemma (3.4(ii) in MA3K4 notes)
        have cardX_cong_m : Nat.card X ≡ m [MOD p] := by
          rw [Set.powersetCard.card G Gp, ordG]
          -- AddCommGroup.modEq_iff_natModEq
          exact choose_prime_pow_mul_modEq p n m hmp
          done

        /- The second way is much longer. We analyse the orbits of left multiplication action by `G` on `X`;
           the MulAction instance for this has already been done in Mathlib -/
        #check MulAction G X

        have orb_contains_elem_containing_one : ∀ S ∈ X, ∃ T ∈ MulAction.orbit G S, 1 ∈ T := by sorry
        have S_and_T_orbs_eq : ∀ S ∈ X, ∀ T ∈ MulAction.orbit G S, MulAction.orbit G S = MulAction.orbit G T := by sorry
        -- may switch this to R_nonempty
        have exists_orbit_not_porder : ∃ S ∈ X, (¬p ∣ Nat.card (MulAction.orbit G S)) := by sorry
        -- We consider the orbits in `X` for which `p` does not divide their order
        let Orbs := {MulAction.orbit G S | S ∈ X}
        let SetT := {T ∈ X | 1 ∈ T}
        let Orbs' := {MulAction.orbit G T | T ∈ SetT}
        let R := {OrbitT ∈ Orbs' | ¬p ∣ Nat.card OrbitT}
        let A := {T ∈ SetT | (¬p ∣ Nat.card (MulAction.orbit G T))}

        -- We have 2 main claims to prove wrt `R`
        -- Claim 1: For any orbit `Orb_G(S)` in `R`, `Stab_G(S)` = `S` (and hence `S` is a Sylow p-subgroup)
        have S_OrbS_mem_R_eq_Stab (T : Finset G) (hS : T ∈ SetT) (hOrbitT : MulAction.orbit G T ∈ R)
             : (MulAction.stabilizer G T).carrier = T := by sorry
        -- have Stab_mem_syl (S : Finset G) (hS : S ∈ X) : ∃ (H : SylowPSubgroup p hp G), (MulAction.stabilizer G S) = H.toSubgroup := by sorry
        --let g : (Orbs → X) := fun ⟨a, b⟩ ↦ (Set.mem_ofPred b).1
        --let f : (R → (syl p hp G)) := fun ⟨U, V, W⟩ ↦ SylowPSubgroup.fromSubgroup p hp G (MulAction.stabilizer G V) (by use n; )
        --|⟨MulAction.orbit G S, _⟩ ⇒ fun (U) ↦ SylowPSubgroup.fromSubgroup p hp G (MulAction.stabilizer G S)

        -- Claim 2: `|R| = |Sylₚ(G)|`
        have cardR_eq_cardSyl : Nat.card R = Nat.card (syl p hp G) := by
          refine Nat.card_eq_of_bijective ?_ ?_
          sorry
          sorry

        -- Thus we compute from the orbits that `|X| ≡ m|Sylₚ(G)|`
        have : Nat.card X ≡ m * Nat.card (syl p hp G) [MOD p] := by sorry

        -- putting our two computations together,  we complete the proof
        have : Nat.card (syl p hp G) ≡ 1 [MOD p] := by sorry
        exact this
        done

end MA4N1



/- DUMP OF FAILED ATTEMPTS AND IDEAS
--have := Fintype.ofFinite G
        --let SetG := (Finset.univ : Finset G) -- the set G defined in the Finset structure, used for Finset.card_powersetCard
        let X := {S : Set G | Nat.card S = Gp}
        let X' := {S : Finset G | S.card = Gp}.toFinset
        --have set_equiv_finset (S : Set G) : S ≃ S.toFinset := by
        /-have Xcard_eq_XPrimecard : X.toFinset ≃ X' := by
          simp only [Set.mem_toFinset]
          refine Equiv.ofBijective (fun s ↦ {x | x ∈ s}.toFinset) ?_
          sorry
        -/
         have X'_eq_Y : X' = Y := by
          ext a
          constructor
          · intro h
            rw[Finset.mem_powersetCard]
            rw [Set.mem_toFinset] at h
            rw [Set.mem_ofPred] at h
            constructor
            · exact Finset.subset_univ a
            · exact h
          · intro h
            rw[Finset.mem_powersetCard] at h
            rw [Set.mem_toFinset]
            rw [Set.mem_ofPred]
            exact h.2

        have Xcard_Xprimecard : X.toFinset.card = X'.card := by
          --let f : Finset (Finset G) → Set (Set G)  := fun s ↦ {x | x ∈ s}
          refine Eq.symm (Finset.card_bijective (fun s ↦ {x | x ∈ s}) ?_ ?_)
          sorry
          sorry
          done
                  /-have : X.toFinset ≃ (Y) := by
          rw [Finset.finsetEquivSet X.toFinset]
          --simp only [Set.mem_toFinset, Finset.mem_powersetCard]
          sorry
          done-/
                  have Xcard_cong_m : Nat.card X ≡ m [MOD p] := by
          have Xcard2 : Nat.card X = Nat.card Y := by

            rw [Nat.card_eq_finsetCard Y, Nat.card_eq_card_toFinset X]


            refine Finset.card_bijective (fun s ↦ s.toFinite.toFinset) ?_ ?_
            refine Function.bijective_iff_has_inverse.mpr ?_
            use (fun s ↦ {x | x ∈ s})
            constructor
            · intro a
              refine Set.ext ?_
              sorry
            sorry
            sorry
            --refine Set.BijOn.finsetCard_eq (fun s ↦ (s.toFinset : Finset G)) ?_
            --(expose_names; exact Finset.card_eq_of_equiv this)
          have Xcard : X.toFinset.card = SetG.card.choose Gp := by

            rw [Finset.card_eq_of_equiv this]
            exact Finset.card_powersetCard Gp SetG
            done
          rw [Nat.card_eq_card_toFinset, Xcard, ordG]
          exact choose_prime_pow_mul_modEq n m p hp hmp
          done

                  /-have mem_Orbs_iff {A : Set (Finset G)}: A ∈ Orbs ↔ ∃ S ∈ X, MulAction.orbit G S = A := by
          constructor
          · intro h
            rw [Set.mem_ofPred] at h
            exact h
          · intro h
            rw [Set.mem_ofPred]
            exact h-/

                    /-have mem_Orbs_iff {A : Set (Finset G)}: A ∈ Orbs ↔ ∃ S ∈ X, MulAction.orbit G S = A := by
          constructor
          · intro h
            rw [Set.mem_ofPred] at h
            exact h
          · intro h
            rw [Set.mem_ofPred]
            exact h-/
        -- let R' := {S ∈ X | MulAction G S ∈ Orbs }
-/
