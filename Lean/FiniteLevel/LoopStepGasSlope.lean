import LoopStepGasRemove
/-!
# Slope of a normalized packet controlled by the price of clearing intervals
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

namespace Step
open Reference Vacuum.Forest

namespace Gas
variable {E V κ : Type} [Fintype κ]

variable {ι : Type} {P : ι → Piece E V κ} {s t : List ι} {z w : ι → ℂ}
  {A : Piece E V κ} {I : Finset E} {f : Reading E V} {a L : ℝ}

theorem toll_mono (P : ι → Piece E V κ) (z : ι → ℂ) (I : Finset E)
    (h : s.Sublist t) : toll P z I s ≤ toll P z I t := by
  induction h with
  | slnil => exact le_rfl
  | cons i _ ih =>
    rw [toll]
    split
    · exact ih
    exact ih.trans (le_add_of_nonneg_left ((P i).drop_nn _))
  | cons_cons _ _ ih =>
    rw [toll,toll]
    split
    · exact ih
    exact add_le_add le_rfl ih

def bill (P : ι → Piece E V κ) (w z : ι → ℂ) (J : ι → Finset E)
    (s : List ι) (B : Finset E) (i : ι) :=
  ‖w i‖ * (P i).cost *
    (if Disjoint B (J i) then toll P z (J i) s else 1)

theorem bill_nn (P : ι → Piece E V κ) (w z : ι → ℂ) (J : ι → Finset E)
    (s : List ι) (B : Finset E) (i : ι) : 0 ≤ bill P w z J s B i := by
  refine mul_nonneg (mul_nonneg (norm_nonneg _) (P i).cost_nn) ?_
  split
  · exact toll_nn .. 
  exact zero_le_one

theorem Pool.control (r : Pool a L P z s f) (x : 0 ≤ L) (v : a ≤ 1)
    {J : ι → Finset E}
    (h : ∀ i ∈ s, w i ≠ 0 → Clear (P i) (J i) f)
    (B : Finset E) (m : E → V) (i : ι) (y : i ∈ s) :
    ‖w i * (P i).bracket (pack P z s f) B m‖ ≤
      bill P w z J s B i * L * Real.exp (a*B.card) := by
  rw [norm_mul,bill]
  by_cases e : w i = 0
  · simp [e]
  split
  · rename_i d
    rw [mul_assoc ‖w i‖,mul_assoc ‖w i‖,mul_assoc ‖w i‖,mul_assoc (P i).cost]
    exact mul_le_mul_of_nonneg_left (clear_bound r x v (h i y e) B m d) (norm_nonneg _)
  rw [mul_one,mul_assoc ‖w i‖,mul_assoc ‖w i‖]
  exact mul_le_mul_of_nonneg_left
    (((r _ (List.Sublist.refl _)).bracket x v (P i)) B m) (norm_nonneg _)

theorem Pool.response (r : Pool a L P z s f) (x : 0 ≤ L) (v : a ≤ 1)
    {J : ι → Finset E} (h : ∀ i ∈ s, w i ≠ 0 → Clear (P i) (J i) f)
    (B : Finset E) (m : E → V) :
    ‖change P w s (pack P z s f) B m‖ ≤
      (s.map (bill P w z J s B)).sum * L * Real.exp (a*B.card) := by
  suffices ∀ u : List ι, (∀ i ∈ u, i ∈ s) →
      ‖change P w u (pack P z s f) B m‖ ≤
        (u.map (bill P w z J s B)).sum * L * Real.exp (a*B.card) from
    this s (fun _ e => e)
  intro u
  induction u with
  | nil => simp [change]
  | cons i u ih =>
    intro g
    rw [change,Pi.add_apply,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
      List.map_cons,List.sum_cons,add_mul,add_mul]
    exact (norm_add_le ..).trans (add_le_add (r.control x v h B m i (g i List.mem_cons_self))
      (ih (fun j e => g j (List.mem_cons_of_mem i e))))

end Gas

end Step

#print axioms Step.Gas.toll_mono
#print axioms Step.Gas.bill_nn
#print axioms Step.Gas.Pool.control
#print axioms Step.Gas.Pool.response

end YMCS.Torus.WilsonLoop.Time
