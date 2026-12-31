module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Definitions

Definitions required to state Sylow's Theorems.

All definitions are specialized to finite groups.
-/

@[expose] public section

namespace MA4N1

section PSubgroups

/-- For a group `G` and a prime `p`, the value of `|G|_p`. -/
noncomputable def maxPDivisor
  (p : ℕ)
  (_hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] : ℕ :=
  p ^ ((Nat.card G).factorization p)


/-- For `p` prime, a `p`-subgroup of a group `G` is a subgroup of order `p^n` for some `n`. -/
structure PSubgroup
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] extends Subgroup G where
  /-- The subgroup's order is a power of `p` -/
  pOrder : ∃ (n : ℕ), Nat.card carrier = p^n

/-- Makes a `p`-subgroup from a subgroup with the `p`-order hypothesis. -/
def PSubgroup.fromSubgroup
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G]
  (H : Subgroup G)
  (hH : ∃ (n : ℕ), Nat.card H.carrier = p ^ n) : PSubgroup p hp G where
    carrier := H.carrier
    mul_mem' := H.mul_mem'
    one_mem' := H.one_mem'
    inv_mem' := H.inv_mem'
    pOrder := hH

/-- Coercion instance to allow `PSubgroup` to be coerced to `Subgroup`. -/
instance
  (G : Type*) [Group G] [Finite G]
  {p : ℕ}
  (hp : Nat.Prime p)
  : CoeSort (PSubgroup p hp G) (Subgroup G) where
    coe H := H.toSubgroup

/-- The cardinality of a `p` subgroup `H` is `|H|_p`. -/
theorem Psubgroup_card_eq_maxPDivisor
  {p : ℕ} {hp : Nat.Prime p}
  {G : Type*} [Finite G] [Group G]
  (H : PSubgroup p hp G) :
  Nat.card H = maxPDivisor p hp H := by
    choose n hn using H.pOrder
    unfold maxPDivisor
    have : Nat.card ↥H.toSubgroup = Nat.card ↑H.carrier := by rfl
    rw [this, hn, Nat.factorization_pow_self hp]

/-- Extensionality theorem, allowing us to prove two PSubgroups are equal whenever their sets are
    equal. -/
theorem PSubgroup.ext
  {p : ℕ}
  {hp : Nat.Prime p}
  {G : Type*} [Finite G] [Group G]
  (A B : PSubgroup p hp G)
  (h : A.carrier = B.carrier) :
  A = B := by
    cases A with
    | mk A hA =>
      cases B with
      | mk B hB =>
        have hAB : A = B := SetLike.coe_injective h
        subst B
        congr

section SylowPSubgroups

/-- For `p` prime, a Sylow `p`-subgroup of a group `G` is a subgroup of order `maxPDivisor p G`. -/
structure SylowPSubgroup
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] extends PSubgroup p hp G where
  /-- The subgroup's order is the maximal power of `p` dividing `G` -/
  maximal_pOrder : Nat.card carrier = maxPDivisor p hp G

/-- Makes a Sylow `p`-subgroup from a `p`-subgroup with the maximal `p`-order hypothesis. -/
def SylowPSubgroup.fromPSubgroup
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G]
  (H : PSubgroup p hp G)
  (hH : Nat.card H.carrier = maxPDivisor p hp G) : SylowPSubgroup p hp G where
    carrier := H.carrier
    mul_mem' := H.mul_mem'
    one_mem' := H.one_mem'
    inv_mem' := H.inv_mem'
    pOrder := H.pOrder
    maximal_pOrder := hH

/-- Makes a Sylow `p`-subgroup from a subgroup with the maximal `p`-order hypothesis. -/
def SylowPSubgroup.fromSubgroup
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G]
  (H : Subgroup G)
  (hH2 : Nat.card H.carrier = maxPDivisor p hp G) : SylowPSubgroup p hp G :=
    have hH1 : ∃ (n : ℕ), Nat.card H.carrier = p ^ n := by
      use ((Nat.card G).factorization p)
      exact hH2
    SylowPSubgroup.fromPSubgroup p hp G (PSubgroup.fromSubgroup p hp G H hH1) hH2

/-- Coercion instance to allow `SylowPSubgroup` to be coerced to `Subgroup`. -/
instance
  (G : Type*) [Group G] [Finite G]
  {p : ℕ}
  (hp : Nat.Prime p)
  : CoeSort (SylowPSubgroup p hp G) (Subgroup G) where
    coe P := P.toSubgroup

/-- Extensionality theorem, allowing us to prove two SylowPSubgroups are equal whenever their sets
    are equal. -/
theorem SylowPSubgroup.ext
  {p : ℕ}
  {hp : Nat.Prime p}
  {G : Type*} [Finite G] [Group G]
  (A B : SylowPSubgroup p hp G)
  (h : A.carrier = B.carrier) :
  A = B := by
    cases A with
    | mk A hA =>
      cases B with
      | mk B hB =>
        have hAB : A = B := by
          apply PSubgroup.ext
          exact h
        subst B
        congr

/-- For a group `G` and a prime `p`, `syl p hp G` is the set of all Sylow `p`-subgroups of `G`. -/
def syl
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] :
  Set (SylowPSubgroup p hp G) := Set.univ

/-- Coercion instance to allow `Set (SylowPSubgroup p hp G)` to be coerced to `Set (Subgroup G)`. -/
instance
  (G : Type*) [Group G] [Finite G]
  {p : ℕ}
  (hp : Nat.Prime p)
  : CoeSort (Set (SylowPSubgroup p hp G)) (Set (Subgroup G)) where
    coe S := (PSubgroup.toSubgroup ∘ SylowPSubgroup.toPSubgroup) '' S

end SylowPSubgroups
end PSubgroups

section Conjugation

/-- Given an implicit group `G`, the conjugate of a subgroup `H` of `G` is `gHg⁻¹`. -/
def conj {G : Type*} [Group G] (g : G) (H : Subgroup G) : Subgroup G :=
  H.map (MulAut.conj g).toMonoidHom

/-- Given a group `G`, two subgroups `H`, `K` are conjugate if `K = gHg⁻¹` for some `g`. -/
def SubgroupsConjugate
  (G : Type*) [Group G]
  (H K : Subgroup G) :=
  (∃ g : G, K = conj g H)

-- TODO? natural lemma from this is SubgroupsConjugate G H K <=> SubgroupsConjugate G K H

/-- Makes a Sylow `p`-subgroup by conjugating an existing Sylow `p`-subgroup. -/
def SylowPSubgroup.fromConjugate
  (p : ℕ) (hp : Nat.Prime p)
  (G : Type*) [Group G] [Finite G]
  (P : SylowPSubgroup p hp G)
  (g : G) : SylowPSubgroup p hp G :=
    let P' := conj g P
    have h : Nat.card P'.carrier = maxPDivisor p hp G := by
      rw [← P.maximal_pOrder]
      let f := Subgroup.equivMapOfInjective P (MulAut.conj g : G →* G) (MulAut.conj g).injective
      exact Eq.symm (Nat.card_eq_of_bijective f.toFun f.bijective)
    SylowPSubgroup.fromSubgroup p hp G P' h

end Conjugation
end MA4N1
