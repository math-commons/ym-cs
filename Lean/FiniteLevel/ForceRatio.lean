import ForceContinue
/-!
# The local analytic observable equals the continued transfer response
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

open Vacuum.Forest
variable (x : Base N) {c D : ℝ}
variable {R : ℝ} {w : ℂ}

lemma row_edges (d : NoSelf N) (β : ℝ) (z : ℂ) (s : Sample N) (i : Fin 2) :
    (∏ y : Base N, edgeRatio e x β z s (y,i)) =
      edgeRatio e x β z s (x,i) * edgeRatio e x β z s (previous x i,i) := by
  let P (y : Base N) := edgeRatio e x β z s (y,i)
  have h : (∏ y ∈ ({x,previous x i} : Finset (Base N)), P y) = ∏ y, P y := by
    refine prod_subset (subset_univ _) (fun y _ v => ?_)
    simp only [mem_insert,mem_singleton,not_or] at v
    have l : dst (y,i) ≠ x := fun r =>
      v.2 (δ_injective i (r.trans (previous_next x i).symm))
    have a : src (y,i) ≠ x := v.1
    simp [P,edgeRatio,Charge.spot,deformed,l,a]
  rw [prod_pair (previous_ne x d i)] at h
  exact h.symm

def offset (β : ℝ) (w : ℂ) := Complex.exp (-(4*drift β w))

lemma match_ratio (d : NoSelf N) (β : ℝ) (w : ℂ) (s : Sample N) :
    four x (fun i => adjusted e x β w i s) =
      change e β x (wick β w) s * offset β w := by
  have y : change e β x (wick β w) s = four x (edgeRatio e x β (wick β w) s) := by
    change (∏ i, edgeRatio e x β (wick β w) s i) = _
    rw [Fintype.prod_prod_type,Finset.prod_comm,Fin.prod_univ_two,
      row_edges e x d,row_edges e x d]
    rfl
  have h : offset β w = Complex.exp (-drift β w)^4 := by
    rw [offset,← Complex.exp_nat_mul]
    norm_num
  have p (i : Fin 2) := adjusted_eq e x d s (x,i) (Or.inl rfl) β w
  have q (i : Fin 2) := adjusted_eq e x d s (previous x i,i) (Or.inr (previous_next x i)) β w
  rw [y,four,four,h,p,q,p,q]
  ring

def score (β : ℝ) (s : Sample N) := (√β:ℝ) * force e x s
lemma match_literal (β : ℝ) (w : ℂ) (s : Sample N) :
    four x (fun i => literal e x β w i s) = Complex.exp (w * score e x β s) := by
  simp only [score,force,four,literal,pure,Complex.ofReal_mul,Complex.ofReal_add,
    ← Complex.exp_add]
  apply congrArg Complex.exp
  ring

#print axioms match_ratio
#print axioms match_literal

end Pulse
end YMCS.Torus.WilsonLoop.Time
