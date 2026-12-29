import LevelGroupBall
/-!
# Collecting infinitely many monomials by their exact finite supports
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Group
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
abbrev Addr (ι : Type) := {S : Finset ι // S.Nonempty}

def addr (a : α) : Addr ι := ⟨T.S a,T.some a⟩

abbrev At (d : Addr ι) := {a : α | addr T a = d}

def slice (d : Addr ι) : Words ι (At T d) where
  S _ := d.val
  some _ := d.property
  d a := T.d a.val
  loc a := T.loc a.val
  color a := T.color a.val
  mem a j := by
    have e : T.S a.val = d.val := congrArg Subtype.val a.property
    exact e ▸ T.mem a.val j

def coeff (d : Addr ι) (a : At T d) := c a.val

lemma by_support (Y : Vec ι) (h : ‖Y‖ ≤ 1) (q : Summable (fun a => ‖c a‖)) :
    read T c Y = ∑ d, read (slice T d) (coeff T c d) Y := by
  have g := (summable T c h q).hasSum.tsum_fiberwise (addr T)
  exact g.tsum_eq.symm.trans (tsum_fintype _)

omit [Fintype ι] in
lemma depends (X Y : Vec ι) (d : Addr ι) (e : ∀ i ∈ d.val, X i = Y i) :
    read (slice T d) (coeff T c d) X = read (slice T d) (coeff T c d) Y := by
  apply tsum_congr
  intro a
  rw [term,term,prodAt,prodAt]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [e _ ((slice T d).mem a i)]

#print axioms by_support
#print axioms depends

end Group

end YMCS.Level.PureGuard
