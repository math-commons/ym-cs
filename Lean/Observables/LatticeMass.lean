import LatticeBoot

/-!
# Exact integer-cut identities for both signed comparison factors
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Five.Exterior.Slab.AlongTime.Lattice
open YMCS.Marked InfiniteBox Padding
open Torus Torus.ShortTrace Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect count side mass)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Stress (leafLog bareList bare_valid unitWeight)
variable {β ε α K H L R C η μ S : ℝ} {l : ℕ}
variable {n j m t s a b c u d r i : ℕ}
variable {T : Finset Vertex} {w : Mesh 1} {p : Fin m → Label}
variable {A : Fin m → Site (rect a b r r)} {D : Fin m → Site (rect a b r s)}
variable {ι : Type*} {φ : Filter ι} {G : ι → Mesh 1} {N M J : ι → ℕ}

lemma mass_error (p : 0 ≤ β) (l a b r s : ℕ) :
    LengthChange.mass β l a b r s =
      exp (error β l (side r s) a b + side r s * log (bareList l β a b 0)) := by
  rw [error,residual,sub_add_cancel,leafLog,exp_log (strict_trace _ p _).2]
  rfl

lemma price_eq (p : 0 ≤ β) (l a b r s : ℕ) :
    LengthChange.price β l a b r s =
      exp (error β l (side r r) a b + error β l (side s s) a b -
        2 * error β l (side r s) a b) - 1 := by
  rw [LengthChange.price,mass_error p,mass_error p,mass_error p,← exp_add,
    sq,← exp_add,← exp_sub]
  congr 2
  unfold LengthChange.side
  push_cast
  ring

lemma factor_eq (p : 0 ≤ β) (l a b r : ℕ) :
    Padding.factor β l a b r r (r+1+r) =
      exp (2 * error β l (side r r) a b - error β l (side (r+1+r) (r+1+r)) a b) := by
  rw [Padding.factor,mass_error p,mass_error p,← exp_add,← exp_sub]
  congr 1
  unfold LengthChange.side
  push_cast
  ring

lemma price_abs (x y z : ℝ) (q : ε ≤ 1/4) (a : x ∈ Set.Icc 0 ε)
    (b : y ∈ Set.Icc 0 ε) (c : z ∈ Set.Icc 0 ε) :
    |exp (x+y-2*z) - 1| ≤ 4*ε := by
  have w := add_one_le_exp (x+y-2*z)
  have v := exp_le_exp.mpr (show x+y-2*z ≤ 2*ε by linarith [a.2,b.2,c.1])
  have u := exp_estimate (show 0 ≤ 2*ε by linarith [a.1,a.2]) (by linarith)
  rw [abs_le]
  constructor <;> linarith [a.1,b.1,c.2]

#print axioms mass_error
#print axioms price_eq
#print axioms factor_eq
#print axioms price_abs

end YMCS.Five.Exterior.Slab.AlongTime.Lattice
