module

public import MA4N1.Lemmas
public import Mathlib.Data.Set.PowersetCard -- for the fact the number of k-subsets of a set of size n is choose n k
--import Mathlib.Data.Nat.Choose.Basic
--import Mathlib.SetTheory.Cardinal.Finite -- Fintype.card_eq_nat_card
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination -- for MulAction G (powersetCard α n) instance
public import Mathlib.Algebra.Group.Action.Pointwise.Finset -- Finset.mulActionFinset
public import Mathlib.GroupTheory.GroupAction.CardCommute

/-!
# Sylow's 4th Theorem

Formalisation Sylow's 4th theorem;
the number of Sylow `p`-subgroups of a finite group `G` is congruent to `1` modulo `p`.
Since we often apply this theorem when considering `|Syl_p(G)|`, we shall state it
equivalently as `|Syl_p(G)| = 1` mod `p`.
-/

@[expose] public section

namespace MA4N1

assert_not_exists Sylow
set_option linter.unusedTactic false
--set_option trace.Meta.synthInstance true
/-
TO DO:
Write |G| = p^n * m where gcd(p,m) = 1 `PROVEN`
Show |X| = m mod p `PROVEN`
G acts on X by left mult `IMPORTED`
Show orbit can be represented by a subset containing 1 `PROVEN`
Represent distinct orbits Orb_G(S_i) with reps s.t. 1 ∈ S_i ∀ i Finset.choose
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

LIST OF IMPORTED RESULTS WE COULD PROVE IN LEMMAS:
Finset.mul_mem_smul_finset_iff
MulAction.orbit_eq_iff


OTHER THOUGHTS:
OPEN CLASSICAL?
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
theorem sylow_four (p : ℕ) (hp : Nat.Prime p)
        : Nat.card (syl p hp G) ≡ 1 [MOD p] := by

        -- we deduce Fintype instances from the fact that `G` is finite
        have := Fintype.ofFinite G

        -- We first set up some variables
        let n := (Nat.card G).factorization p
        let Gp := maxPDivisor p hp G -- |G|ₚ
        let m := Nat.card G / Gp -- so that |G| = |G|ₚ * m
        /- We verify `|G| = pⁿ * m`-/
        have ordG : Nat.card G = p ^ n * m := by
          exact Nat.eq_mul_of_div_eq_right (Nat.ordProj_dvd (Nat.card G) p) rfl
          done

        --have Gp_eq_pow_p_n : Gp = p^n := by rfl

        /- we write `|G|` like this to use the fact m and p are coprime -/
        have hmp : Nat.Coprime m p := by
          refine Nat.gcd_eq_one_iff.mpr ?_
          intro k hm hp2
          rw [Nat.dvd_prime hp] at hp2

          have k_neq_p : k ≠ p := by
            by_contra h
            rw [dvd_def, h] at hm
            obtain ⟨c, hc⟩ := hm
            rw [hc, ← mul_assoc, ← Nat.pow_add_one p n] at ordG
            clear * - hp n ordG
            have n_add_one_leq_n : n+1 ≤ (Nat.card G).factorization p:= by
              refine (Nat.Prime.pow_dvd_iff_le_factorization hp ?_).mp ?_
              · exact Ne.symm (NeZero.ne' (Nat.card G))
              · exact Dvd.intro c (Eq.symm ordG)
            subst n
            have contra : 1 ≤ 0 := by exact Nat.add_le_add_iff_left.mp n_add_one_leq_n
            exact Nat.not_succ_le_zero 0 contra
            done

          exact (Classical.or_iff_not_imp_right.mp hp2) k_neq_p
          done

        /- The proof revolves around the the subsets of `G` of size `|G|ₚ`, in particular
           we compute its cardinality mod p in two ways -/
        let X := Set.powersetCard G Gp

        /-  The first way is the more direct, following from the number theory lemma
            (3.4(ii) in MA3K4 notes)
        -/
        have cardX_cong_m : Nat.card X ≡ m [MOD p] := by
          rw [Set.powersetCard.card G Gp, ordG]
          exact choose_prime_pow_mul_modEq p hp n m hmp
          done

        /-  The second way is much longer. We analyse the orbits of left multiplication action by
            `G` on `X`;
            the MulAction instance for this has already been done in Mathlib
        -/
        #check MulAction G X
        -- Again we deduce Fintype instances from the fact our types are finite
        have := Fintype.ofFinite (Quotient (MulAction.orbitRel G ↑X))
        #check MulAction.selfEquivSigmaOrbits' G X
        #check MulAction.card_eq_sum_card_group_div_card_stabilizer' G X
        --have : Finite.finite_mulAction_orbit G X
        --have : Nat.card X = ∑ x : MulAction.orbitRel.Quotient G X, Nat.card x.orbit := by exact?
        --let AA := {x | x ∈ MulAction.orbitRel.Quotient G X}


        have orb_contains_elem_containing_one : ∀ S ∈ X, ∃ T ∈ MulAction.orbit G S, 1 ∈ T := by
          intro S hS
          have exists_elem_S : ∃ x, x ∈ S := by
            rw [Set.powersetCard.mem_iff] at hS
            refine Finset.Nonempty.exists_mem ?_
            have : 0 < Gp := by calc
              _ < p^n := by exact Nat.ordProj_pos (Nat.card G) p
              _ = _ := by rfl
            rw [← hS] at this
            exact Finset.card_pos.mp this
            done
          obtain ⟨x, hx⟩ := exists_elem_S
          use x⁻¹ • S
          constructor
          · exact MulAction.mem_orbit S x⁻¹
          · have in_orb : x⁻¹ * x ∈ x⁻¹ • S := by exact (Finset.mul_mem_smul_finset_iff x⁻¹).mpr hx
            have eq_one : x⁻¹ * x = 1 := by exact inv_mul_cancel x
            rw [eq_one] at in_orb
            exact in_orb
          done



        have S_and_T_orbs_eq :
        ∀ S ∈ X, ∀ T ∈ MulAction.orbit G S, MulAction.orbit G S = MulAction.orbit G T := by
          intro S hS T hT
          exact Eq.symm (MulAction.orbit_eq_iff.mpr hT)
          done

        -- may switch this to R_nonempty
        have exists_orbit_not_porder : ∃ S ∈ X, (¬p ∣ Nat.card (MulAction.orbit G S)) := by sorry

        -- We consider the orbits in `X` for which `p` does not divide their order
        let Orbs := {MulAction.orbit G S | S ∈ X}
        have := Fintype.ofFinite
        let SetT := {T ∈ X | 1 ∈ T}
        let Orbs' := {MulAction.orbit G T | T ∈ SetT}
        let R := {OrbitT ∈ Orbs | ¬p ∣ Nat.card OrbitT}
        --let A := {T ∈ SetT | (¬p ∣ Nat.card (MulAction.orbit G T))}
        have cardX_eq_sum_cardOrbs : Nat.card X = ∑ O ∈ Orbs, Nat.card O := by sorry

        have ooo : ∀ O ∈ Orbs, ∃ T ∈ O, T ∈ SetT := by
          intro O hO
          sorry

        -- We have 2 main claims to prove wrt `R`
        /-  Claim 1: For any orbit `Orb_G(S)` in `R`, `Stab_G(S)` = `S`
            (and hence `S` is a Sylow p-subgroup)
        -/
        have T_OrbT_mem_R_eq_Stab (T : Finset G) (hT : T ∈ SetT) (hOrbitT : MulAction.orbit G T ∈ R)
             : (MulAction.stabilizer G T).carrier = T := by
             rw [← Set.subset_iff_eq_of_ncard_le ?_ ?_]
             · intro g hg
               have : g • T = T := by exact Finset.val_inj.mp (congrArg Finset.val hg)
               have : 1 ∈ T := hT.2
               have : g = g * 1 := by exact Eq.symm (MulOneClass.mul_one g)
               expose_names
               rw[this, ← this_4]
               have : g * 1 ∈ g • T := by exact (Finset.mul_mem_smul_finset_iff g).mpr this_5
               exact Finset.mem_coe.mpr this
               done
             · have z :
              Nat.card G = Nat.card (MulAction.orbit G T) * Nat.card (MulAction.stabilizer G T) := by
                sorry
               have aaa := hOrbitT.2
               have : ¬p ∣ Nat.card (MulAction.orbit G T) := by exact Not.imp aaa fun a ↦ a
               have : ¬p ∣ Nat.card G / Nat.card (MulAction.stabilizer G T) := by sorry
               sorry
               done
             exact Finset.finite_toSet T
             done
        -- have Stab_mem_syl (S : Finset G) (hS : S ∈ X) : ∃ (H : SylowPSubgroup p hp G), (MulAction.stabilizer G S) = H.toSubgroup := by sorry
        --let g : (Orbs → X) := fun ⟨a, b⟩ ↦ (Set.mem_ofPred b).1
        --let f : (R → (syl p hp G)) := fun ⟨U, V, W⟩ ↦ SylowPSubgroup.fromSubgroup p hp G (MulAction.stabilizer G V) (by use n; )
        --|⟨MulAction.orbit G S, _⟩ ⇒ fun (U) ↦ SylowPSubgroup.fromSubgroup p hp G (MulAction.stabilizer G S)
        let g : (R → Orbs) := fun ⟨O, hO⟩ ↦ ⟨O, hO.1⟩
        let f : (Orbs → SetT) := fun ⟨a,b⟩ ↦ ⟨Classical.choose (ooo a b) , (Classical.choose_spec (ooo a b)).2⟩
        --let h : (SetT → (syl p hp G)) := fun ⟨T, hT⟩ ↦ ⟨SylowPSubgroup.fromSubgroup p hp G (MulAction.stabilizer G T) (by use n; sorry) (sorry), True.intro⟩
        have (O : Set (Finset G)) (hO : O ∈ R) : Nat.card (MulAction.stabilizer G (f ⟨O, hO.1⟩).1).carrier = p^n := by
          sorry
          done
        let R_toSyl : (R → (syl p hp G)) := fun ⟨O, hO⟩ ↦
           ⟨SylowPSubgroup.fromSubgroup p hp G (MulAction.stabilizer G (f ⟨O, hO.1⟩).1) (this O hO), True.intro⟩
        -- Claim 2: `|R| = |Sylₚ(G)|`
        have cardR_eq_cardSyl : Nat.card R = Nat.card (syl p hp G) := by
          refine Nat.card_eq_of_bijective R_toSyl ?_
          constructor
          · intro A B hAB
            rw??
            sorry
          · intro P
            sorry
          done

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

                have : Fintype Orbs := by
          have : ∀ S ∈ X, MulAction.orbit G S ⊆ X := by
            intro S hS O hO
            refine Set.powersetCard.mem_iff.mpr ?_
            have : O.card = S.card := by sorry
            rw [this]
            exact Set.powersetCard.mem_iff.mp hS
          have : Nat.card X ≤ Nat.card Orbs := by sorry
          sorry
          done
-/
