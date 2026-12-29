import LoopMarkedRetain

/-!
# Summing the leading difference and every lower degree in one absolute series
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} {d : (α →₀ ℕ) → ℕ}
    {v w : YMCS.Evaluation.Value (α →₀ ℕ)} {n : ℕ}
    (add : ∀ i j, d (i+j) = d i + d j) (zero : d 0 = 0)
    {X Y : Taylor α} {z u : ℂ}

lemma change_mode (j : ℕ) (X : Taylor α) :
    HasSum (fun m => if d m = j then (v.atM m-w.atM m) * entry m X else 0)
      (change d v w j X) := by
  refine ((has_mode d v j X).sub (has_mode d w j X)).congr_fun ?_
  intro m
  simp only [sub_mul]
  split <;> simp

lemma Coincide.lower (h : Coincide d v w n X) :
    HasSum (fun m => if d m < n then (v.atM m-w.atM m)*entry m X else 0) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have y := change_mode (v:=v) (w:=w) (d:=d) n X
    rw [changed,h n (by omega),sub_self] at y
    have k := (ih (h.weaken (by omega))).add y
    rw [add_zero] at k
    refine k.congr_fun fun m => ?_
    split_ifs <;> first | omega | simp

lemma Coincide.leading (h : Coincide d v w n X) :
    HasSum (fun m => if d m ≤ n then (v.atM m-w.atM m)*entry m X else 0)
      (change d v w n X) := by
  have k := h.lower.add (change_mode (d:=d) (v:=v) (w:=w) n X)
  rw [zero_add] at k
  refine k.congr_fun fun m => ?_
  split_ifs <;> first | omega | simp

#print axioms change_mode
#print axioms Coincide.lower
#print axioms Coincide.leading
end YMCS.Torus.WilsonLoop.Marked.High

