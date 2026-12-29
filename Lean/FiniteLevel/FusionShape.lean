import DiskGate
/-!
# Two mixed clovers in the interior of a fixed octant
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox FiveBox
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong
open InfiniteBox.FiniteRead.Fusion.Strong.Eight
open XJ.Match.Cross.Gram.Board (Vertex)
variable {I : Type} [Fintype I]
variable {l r n : ℕ} {c : Free.Span} {d u v : ℝ}

def pairAt (c : Free.Span) (d : ℝ) : Plan 2 :=
  ⟨fun _ => Elementary.mixed,
   ![![c.size/4,c.size/4,c.size/4-d/2],![c.size/4,c.size/4,c.size/4+d/2]]⟩

theorem fits (p : 0 < d) (q : d < c.size/2) : Free.Fits (pairAt c d) c := by
  intro j i
  have := c.pos
  fin_cases j <;> fin_cases i <;> norm_num [pairAt] <;> constructor <;> linarith

theorem valid (p : 0 < d) (q : d < c.size/2) : Valid (pairAt c d) := by
  refine ⟨?_,fun j i => (fits p q j i).1⟩
  intro j k h
  have e := congrFun h (⟨2,by decide⟩ : Axis)
  fin_cases j <;> fin_cases k <;> first | rfl | (norm_num [pairAt] at e; linarith)

def two (l : ℕ) (c : Free.Span) (d : ℝ) :=
  InfiniteBox.physical l (pairAt c d) (Free.cube c)
def sixteen (l : ℕ) (c : Free.Span) (d : ℝ) :=
  Free.free_octet l (pairAt c d) c

lemma scaled_two (l : ℕ) (c : Free.Span) (d : ℝ) :
    ‖(d:ℂ)^6 * two l c d‖ = d^6 * LocalPair.target l c (pairAt c d) := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,← abs_pow,abs_of_nonneg
    (show 0 ≤ d^6 by positivity)]
  rfl
lemma scaled_sixteen (l : ℕ) (c : Free.Span) (d : ℝ) :
    ‖(d:ℂ)^48 * sixteen l c d‖ = d^48 * LocalPair.copies l c (pairAt c d) := by
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,← abs_pow,abs_of_nonneg
    (show 0 ≤ d^48 by positivity)]
  rfl

#print axioms fits
#print axioms valid
#print axioms scaled_two
#print axioms scaled_sixteen

end YMCS.Marked.FiniteLevel.MixedUV
