import LoopTimePad
/-!
# Admissibility of clocks with a common gap after the reflection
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

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal
open History

def stride (G : Grid I) (j : I) (t : ℝ) (d : ℤ) (v : ℝ) :=
  if v ≤ 0 then G.symClock j v else G.symClock j (v-t) + d

lemma Grows.stride (a : G.Grows f) (b : G.At f z t) (w : Tape ℝ) :
    G.Tracks f (fun j => G.stride j t (z j)) w := by
  intro x _
  by_cases h : x.1 ≤ 0
  · simp only [Grid.stride,if_pos h]
    exact a.odd_at _
  simp only [Grid.stride,if_neg h]
  simpa only [sub_add_cancel] using (a.odd_at (x.1-t)).add b

lemma stride_splice (G : Grid I) (j : I) (x y : History)
    (d : ℤ) (h : 0 < t) :
    retime (G.stride j t d) (reverse x.word ++ move t y.word) =
      reverse (retime (G.symClock j) x.word) ++ move d (retime (G.symClock j) y.word) := by
  simp only [reverse,move,retime_append,retime_retime]
  refine congrArg₂ (· ++ ·) (retime_congr ?_) (retime_congr ?_)
  · intro p m
    rw [stride,if_pos (neg_nonpos.mpr (x.forward p m)),symClock_neg]
  intro p m
  rw [stride,if_neg (add_pos_of_nonneg_of_pos (y.forward p m) h).not_ge,
    add_sub_cancel_right]

lemma HasLimit.splice (a : G.HasLimit f l S) (x y : History) {s : ℝ≥0}
    (c : 0 < s) (b : G.At f z s) :
    Tendsto (fun j => pair (G.beta j) l (G.loops j) (retime (G.symClock j) x.word)
      (move (z j) (retime (G.symClock j) y.word))) f (𝓝 (overlap S x (later s y))) := by
  apply Tendsto.congr' _ (a.sample (a.grows.stride b (reverse x.word ++ move (s:ℝ) y.word)))
  exact Eventually.of_forall fun j => by
    exact congrArg (moment (G.beta j) l (G.loops j)) (stride_splice G j x y (z j) c)

def rebound (G : Grid I) (l : ℕ) (x : History) (d : I → ℤ) (j : I) :=
  echo (G.beta j) l (G.loops j) (retime (G.symClock j) x.word) (d j)

lemma HasLimit.rest (a : G.HasLimit f l S) (x : History) :
    Tendsto (G.rebound l x (fun _ => 0)) f (𝓝 (overlap S x x).re) := by
  unfold rebound
  simpa only [overlap,echo,move_zero,Function.comp_def] using
    (Complex.continuous_re.tendsto _).comp (a.kernel x.word x.word)

lemma HasLimit.tick (a : G.HasLimit f l S) (x : History) {s : ℝ≥0} (c : 0 < s) :
    Tendsto (G.rebound l x (fun j => G.ticks j s)) f (𝓝 (overlap S x (later s x)).re) :=
  (Complex.continuous_re.tendsto _).comp (a.splice x x c (a.grows.tick c))

end Grid

#print axioms Grid.Grows.stride
#print axioms Grid.stride_splice
#print axioms Grid.HasLimit.splice
#print axioms Grid.HasLimit.rest
#print axioms Grid.HasLimit.tick

end YMCS.Torus.WilsonLoop.Time
