import LoopMarkedSampleLog

/-!
# Calculus at the first order at which two decorated coefficient series differ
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

def Coincide (d : (α →₀ ℕ) → ℕ) (v w : YMCS.Evaluation.Value (α →₀ ℕ))
    (n : ℕ) (X : Taylor α) : Prop :=
  ∀ j < n, sample d v j X = sample d w j X

def change (d : (α →₀ ℕ) → ℕ) (v w : YMCS.Evaluation.Value (α →₀ ℕ))
    (n : ℕ) : Taylor α →L[ℝ] ℂ :=
  sample d v n - sample d w n

lemma changed (X : Taylor α) :
    change d v w n X = sample d v n X - sample d w n X := rfl

lemma Coincide.weaken (h : Coincide d v w n X) {m : ℕ} (e : m ≤ n) :
    Coincide d v w m X := fun j k => h j (k.trans_le e)

lemma Coincide.sub (h : Coincide d v w n X) (k : Coincide d v w n Y) :
    Coincide d v w n (X-Y) := by
  intro j hj
  rw [map_sub,map_sub,h j hj,k j hj]

include zero in
lemma coincident_one : Coincide d v w n 1 := by
  intro j _
  rw [sample_one _ _ _ zero,sample_one _ _ _ zero]

include add

lemma Coincide.mul (h : Coincide d v w n X) (k : Coincide d v w n Y) :
    Coincide d v w n (X*Y) := by
  intro j hj
  rw [sample_product _ _ _ add,sample_product _ _ _ add]
  refine sum_congr rfl ?_
  intro i hi
  have := mem_range.mp hi
  rw [h i (by omega),k (j-i) (by omega)]

lemma change_mul (h : Coincide d v w n X) (k : Coincide d v w n Y) :
    change d v w n (X*Y) = change d v w n X * sample d v 0 Y +
      sample d w 0 X * change d v w n Y := by
  rw [changed,sample_product _ _ _ add,sample_product _ _ _ add,← sum_sub_distrib]
  let f (i : ℕ) := change d v w i X * sample d v (n-i) Y
  let g (i : ℕ) := sample d w i X * change d v w (n-i) Y
  calc
    _ = ∑ i ∈ range (n+1), (f i + g i) := by
      refine sum_congr rfl (fun i _ => ?_)
      simp only [f,g,changed]
      ring
    _ = f n + g 0 := by
      rw [sum_add_distrib]
      congr 1
      · refine sum_eq_single_of_mem n (mem_range.mpr (by omega)) ?_
        intro i hi e
        have := mem_range.mp hi
        simp [f,changed,h i (by omega)]
      refine sum_eq_single_of_mem 0 (mem_range.mpr (by omega)) ?_
      intro i hi e
      have := mem_range.mp hi
      simp [g,changed,k (n-i) (by omega)]
    _ = _ := by simp [f,g]

#print axioms Coincide.weaken
#print axioms Coincide.sub
#print axioms Coincide.mul
#print axioms change_mul
end YMCS.Torus.WilsonLoop.Marked.High

