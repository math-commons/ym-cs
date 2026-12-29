import PeriodReduction
/-!
# Equivalence of integer periods gives an exact bijection of sites
The inverse is constructed by exchanging the two integer coordinates
again. No division by a possibly even translation is involved.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Periods
open Lattice Torus.Bridge Chart
variable {X Y T : ℕ+} {m : ℤ}

variable {U V : ℕ+} {k : ℤ}

def Period (T X : ℕ+) (m t x : ℤ) :=
  ∃ a b : ℤ, t = T.val*a ∧ x = m*a + X.val*b

theorem reduced_eq (T X : ℕ+) (m t x u y : ℤ) :
    reduce T X m t x = reduce T X m u y ↔ Period T X m (u-t) (y-x) := by
  have h : (T.val:ℤ) ≠ 0 := by exact_mod_cast T.pos.ne'
  simp only [reduce,Prod.mk.injEq,ZMod.intCast_eq_intCast_iff_dvd_sub]
  have r (a : ℤ) (e : u-t = T.val*a) :
      u/(T.val:ℤ) = t/T.val+a := by
    rw [show u = t + T.val*a by linarith,Int.add_mul_ediv_left _ _ h]
  constructor
  · rintro ⟨⟨a,e⟩,⟨b,f⟩⟩
    refine ⟨a,b,e,?_⟩
    rw [r a e,mul_add] at f
    linarith only [f]
  rintro ⟨a,b,e,f⟩
  refine ⟨⟨a,e⟩,b,?_⟩
  rw [r a e,mul_add]
  linarith only [f]

def Dual (T X : ℕ+) (m : ℤ) (U V : ℕ+) (k : ℤ) :=
  ∀ t x : ℤ, Period T X m t x ↔ Period U V k x t

namespace Dual

theorem symm (h : Dual T X m U V k) : Dual U V k T X m :=
  fun x t => (h t x).symm

def flip (U V : ℕ+) (k : ℤ) (z : Rect T X) : Rect U V :=
  reduce U V k z.2.val z.1.val

lemma flip_eq (h : Dual T X m U V k) (t x : ℤ) :
    flip U V k (reduce T X m t x) = reduce U V k x t := by
  have e := (reduced_eq _ _ _ _ _ _ _).mp (reduced_all T X m (reduce T X m t x))
  unfold flip
  exact (reduced_eq _ _ _ _ _ _ _).mpr ((h _ _).mp e)

def bijection (h : Dual T X m U V k) : Rect T X ≃ Rect U V where
  toFun := flip U V k
  invFun := flip T X m
  left_inv z := (h.symm.flip_eq _ _).trans (reduced_all _ _ _ z)
  right_inv z := (h.flip_eq _ _).trans (reduced_all _ _ _ z)

lemma bijection_reduce (h : Dual T X m U V k) (t x : ℤ) :
    h.bijection (reduce T X m t x) = reduce U V k x t := h.flip_eq t x

end Dual
end Periods

#print axioms Periods.reduced_eq
#print axioms Periods.Dual.symm
#print axioms Periods.Dual.flip_eq
#print axioms Periods.Dual.bijection_reduce

end FiveBox
end YMCS.Marked.FiniteLevel
