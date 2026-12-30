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

section PSubgroup_and_isPGroup
/-! Showing that our definition of a `p`-subgroup is equivalent to the one from Mathib. -/

/-- Makes an `MA4N1.PSubgroup p hp G` from a `Subgroup G` with `IsPGroup p`. -/
def IsPGroup.fromPSubgroup
  (H : MA4N1.PSubgroup p hp G) :
  { K : Subgroup G // IsPGroup p K } :=
    have : IsPGroup p H.toSubgroup := by
      obtain ⟨_, hn⟩ := H.pOrder
      exact IsPGroup.of_card hn
    ⟨H.toSubgroup, this⟩

/-- Makes a `Subgroup G` with `IsPGroup p` from an `MA4N1.PSubgroup p hp G`. -/
def PSubgroup.fromIsPGroup
  (H : { K : Subgroup G // IsPGroup p K }) :
  MA4N1.PSubgroup p hp G :=
    have _ : Fact (p.Prime) := ⟨hp⟩
    have order : ∃ n : ℕ, Nat.card H = p^n := (H.2).exists_card_eq
    MA4N1.PSubgroup.fromSubgroup p hp G H order

/-- Shows that the above two functions are inverses, i.e. that our definition of `PSubgroup` is
    in bijection with the subtype `{ K : Subgroup G // IsPGroup p K }` using `IsPGroup` from
    Mathlib. -/
example : Function.LeftInverse (IsPGroup.fromPSubgroup p hp G) (PSubgroup.fromIsPGroup p hp G)
  ∧ Function.RightInverse (IsPGroup.fromPSubgroup p hp G) (PSubgroup.fromIsPGroup p hp G) := by
    exact ⟨congrFun rfl, congrFun rfl⟩

end PSubgroup_and_isPGroup

section SylowPSubgroup_and_Sylow
/-! Showing that our definition of a Sylow `p`-subgroup is equivalent to the one from Mathib. -/

/-- Makes an `MA4N1.SylowPSubgroup p hp G` from a `Sylow p G`. -/
def Sylow.fromSylowPSubgroup
  (S : MA4N1.SylowPSubgroup p hp G) :
  Sylow p G :=
    have _ : Fact p.Prime := ⟨hp⟩
    Sylow.ofCard S.toSubgroup S.maximal_pOrder

/-- Makes a `Sylow p G` from an `MA4N1.SylowPSubgroup p hp G`. -/
def SylowPSubgroup.fromSylow
  (S : Sylow p G) :
  MA4N1.SylowPSubgroup p hp G :=
    have _ : Fact p.Prime := ⟨hp⟩
    let P : MA4N1.PSubgroup p hp G := by
      exact PSubgroup.fromIsPGroup p hp G ⟨S.toSubgroup, Sylow.isPGroup' S⟩
    have hcard : P.carrier.ncard = MA4N1.maxPDivisor p hp G := by
      change Nat.card S.toSubgroup = MA4N1.maxPDivisor p hp G
      exact Sylow.card_eq_multiplicity S
    MA4N1.SylowPSubgroup.fromPSubgroup p hp G P hcard

/-- Shows that the above two functions are inverses, i.e. that our definition of `SylowPSubgroup` is
    in bijection with the definition `Sylow` from Mathlib. -/
example : Function.LeftInverse (Sylow.fromSylowPSubgroup p hp G) (SylowPSubgroup.fromSylow p hp G)
  ∧ Function.RightInverse (Sylow.fromSylowPSubgroup p hp G) (SylowPSubgroup.fromSylow p hp G) := by
    exact ⟨congrFun rfl, congrFun rfl⟩

end SylowPSubgroup_and_Sylow

end MA4N1_consistency
