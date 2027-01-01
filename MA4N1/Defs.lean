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
  (p : ℕ)
  (hp : Nat.Prime p)
  : CoeTC (PSubgroup p hp G) (Subgroup G) := ⟨PSubgroup.toSubgroup⟩

attribute [coe] PSubgroup.toSubgroup

theorem PSubgroup.coe_toSubgroup
    {G : Type*} [Group G] [Finite G] {p : ℕ} {hp : Nat.Prime p}
    (P : PSubgroup p hp G) :
    (P : Subgroup G) = P.toSubgroup := rfl

/-- Extensionality theorem, allowing us to prove two PSubgroups are equal whenever their sets are
    equal. -/
@[ext]
theorem PSubgroup.ext
  {p : ℕ}
  {hp : Nat.Prime p}
  {G : Type*} [Finite G] [Group G]
  (A B : PSubgroup p hp G)
  (h : (A.carrier = B.carrier)) :
  A = B := by
    cases A with
    | mk A hA =>
      cases B with
      | mk B hB =>
        have hAB : A = B := SetLike.coe_injective h
        subst B
        congr

/-- `SetLike` instance for `PSubgroup` so that it can be treated as a set. -/
instance (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p)
  : SetLike (PSubgroup p hp G) G where
    coe P := P.carrier
    coe_injective A B h := PSubgroup.ext A B h

/-- `SubgroupClass` instance for `PSubgroup` so that it can be treated as a subgroup. -/
instance (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p)
  : SubgroupClass (PSubgroup p hp G) G where
    mul_mem {P} := P.mul_mem
    one_mem {P} := P.one_mem
    inv_mem {P} := P.inv_mem

/-- The cardinality of a `p` subgroup `H` is `|H|_p`. -/
theorem Psubgroup_card_eq_maxPDivisor
  {p : ℕ} {hp : Nat.Prime p}
  {G : Type*} [Finite G] [Group G]
  (H : PSubgroup p hp G) :
  Nat.card H = maxPDivisor p hp ↥H := by
    choose n hn using H.pOrder
    unfold maxPDivisor
    have : Nat.card ↥H = Nat.card ↑H.carrier := by rfl
    rw [this, hn, Nat.factorization_pow_self hp]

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

/-- Coercion instance to allow `SylowPSubgroup` to be coerced to `PSubgroup`. -/
instance
  (G : Type*) [Group G] [Finite G]
  {p : ℕ}
  (hp : Nat.Prime p)
  : CoeTC (SylowPSubgroup p hp G) (PSubgroup p hp G) := ⟨SylowPSubgroup.toPSubgroup⟩

attribute [coe] SylowPSubgroup.toPSubgroup

instance
  (G : Type*) [Group G] [Finite G]
  {p : ℕ}
  (hp : Nat.Prime p)
  : CoeTC (SylowPSubgroup p hp G) (Subgroup G) := ⟨fun S => S.toPSubgroup.toSubgroup⟩

@[simp]
theorem SylowPSubgroup.coe_toPSubgroup
    {G : Type*} [Group G] [Finite G] {p : ℕ} {hp : Nat.Prime p}
    (P : SylowPSubgroup p hp G) :
    (P : PSubgroup p hp G) = P.toPSubgroup := rfl

@[simp]
theorem SylowPSubgroup.coe_toSubgroup
    {G : Type*} [Group G] [Finite G] {p : ℕ} {hp : Nat.Prime p}
    (P : SylowPSubgroup p hp G) :
    (P : Subgroup G) = P.toPSubgroup.toSubgroup := rfl

/-- Extensionality theorem, allowing us to prove two SylowPSubgroups are equal whenever their sets
    are equal. -/
@[ext]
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

/-- `SetLike` instance for `PSubgroup` so that it can be treated as a set. -/
instance (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p)
  : SetLike (SylowPSubgroup p hp G) G where
    coe P := P.carrier
    coe_injective A B h := SylowPSubgroup.ext A B h

/-- `SubgroupClass` instance for `PSubgroup` so that it can be treated as a subgroup. -/
instance (G : Type*) [Group G] [Finite G]
  (p : ℕ)
  (hp : Nat.Prime p)
  : SubgroupClass (SylowPSubgroup p hp G) G where
    mul_mem {P} := P.mul_mem
    one_mem {P} := P.one_mem
    inv_mem {P} := P.inv_mem

/-- For a group `G` and a prime `p`, `syl p hp G` is the set of all Sylow `p`-subgroups of `G`. -/
def syl
  (p : ℕ)
  (hp : Nat.Prime p)
  (G : Type*) [Finite G] [Group G] :
  Set (SylowPSubgroup p hp G) := Set.univ

instance {G : Type*} [Group G] [Finite G] {p : ℕ} {hp : Nat.Prime p} :
    CoeTC (Set (SylowPSubgroup p hp G)) (Set (Subgroup G)) where
  coe X := (fun S : SylowPSubgroup p hp G => (↑S : Subgroup G)) '' X

@[simp]
theorem SylowPSubgroup.coe_set_toSubgroup
    {G : Type*} [Group G] [Finite G] {p : ℕ} {hp : Nat.Prime p}
    (X : Set (SylowPSubgroup p hp G)) :
    (↑X : Set (Subgroup G)) = (fun S : SylowPSubgroup p hp G => (↑S : Subgroup G)) '' X :=
  rfl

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
