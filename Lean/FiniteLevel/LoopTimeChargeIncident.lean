import LoopTimeChargeFork
/-!
# Only the two nearest temporal faces in each transverse direction are tilted
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

variable (x : Base N)

def previous (i : Fin 2) : Base N := if i = 0 then (x.1-1,x.2) else (x.1,x.2-1)

lemma previous_next (i : Fin 2) : δ i (previous x i) = x := by
  fin_cases i <;> simp [δ,previous]

lemma previous_ne (d : NoSelf N) (i : Fin 2) : x ≠ previous x i := by
  intro h
  apply d (previous x i,i)
  exact h.symm.trans (previous_next x i).symm

def shiftFactor (β t : ℝ) (b : Sample N) (u : Fin (n+1)) (i : Plane.Edge N) :=
  Complex.exp (β * (spot e x t b u i - spot e x 0 b u i))

lemma remote_factor (β t : ℝ) (b : Sample N) (u : Fin (n+1)) (i : Plane.Edge N)
    (s : src i ≠ x) (v : dst i ≠ x) : shiftFactor e x β t b u i = 1 := by
  simp [shiftFactor,spot,deformed,s,v]

lemma incident (d : NoSelf N) (β t : ℝ) (b : Sample N) (u : Fin (n+1)) (i : Fin 2) :
    (∏ y : Base N, shiftFactor e x β t b u (y,i)) =
      shiftFactor e x β t b u (x,i) * shiftFactor e x β t b u (previous x i,i) := by
  let P (y : Base N) := shiftFactor e x β t b u (y,i)
  have h : (∏ y ∈ ({x,previous x i} : Finset (Base N)), P y) = ∏ y, P y := by
    refine prod_subset (subset_univ _) (fun y _ v => ?_)
    simp only [mem_insert,mem_singleton,not_or] at v
    exact remote_factor e x β t b u (y,i) v.1 fun r =>
      v.2 (δ_injective i (r.trans (previous_next x i).symm))
  rw [prod_pair (previous_ne x d i)] at h
  exact h.symm

end Charge

#print axioms Charge.previous_next
#print axioms Charge.previous_ne
#print axioms Charge.remote_factor
#print axioms Charge.incident

end YMCS.Torus.WilsonLoop.Time
