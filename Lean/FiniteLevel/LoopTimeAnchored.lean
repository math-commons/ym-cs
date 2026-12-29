import LoopTimeAligned
/-!
# Convergence of two-sided kernels with independently anchored clocks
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

open scoped NNReal InnerProductSpace
open UnitTime

open History
variable {X Y : Film I} {x y : History}

lemma Aligned.kernel (h : G.Aligned f X x) (k : G.Aligned f Y y) (a : G.HasLimit f l S) :
    Tendsto (fun j => pair (G.beta j) l (G.loops j) (X j) (Y j)) f (𝓝 (overlap S x y)) := by
  obtain ⟨p,b,c,d⟩ := h
  obtain ⟨q,u,v,w⟩ := k
  let m := fun j t => if t < 0 then -p j (-t) else q j t
  have e (t) : G.At f (fun j => m j t) t := by
    by_cases s : t < 0
    · simp only [m,if_pos s]
      simpa only [neg_neg] using (c (-t)).neg
    simp only [m,if_neg s]
    exact v _
  have r : G.Tracks f m (reverse x.word ++ y.word) := fun _ _ => e _
  refine (a.sample r).congr fun j => ?_
  simp only [Grid.sample,pair,d,w,reverse,retime_append,retime_retime]
  apply congrArg (moment _ _ _)
  refine congrArg₂ (· ++ ·) (retime_congr ?_) (retime_congr ?_)
  · intro i z
    rcases (x.forward _ z).eq_or_lt with t|t
    · simp [m,← t,u,b]
    simp only [m,if_pos (neg_neg_of_pos t),neg_neg]
  intro i z
  exact if_neg (y.forward _ z).not_gt

lemma Aligned.echo_zero (h : G.Aligned f X x) (a : G.HasLimit f l S) :
    Tendsto (fun j => echo (G.beta j) l (G.loops j) (X j) 0) f (𝓝 (overlap S x x).re) := by
  simp only [echo,move_zero]
  exact Complex.continuous_re.continuousAt.tendsto.comp (Aligned.kernel h h a)

lemma Aligned.echo_move (h : G.Aligned f X x) (a : G.HasLimit f l S)
    {s : ℝ≥0} (p : 0 < s) (k : G.At f z s) :
    Tendsto (fun j => echo (G.beta j) l (G.loops j) (X j) (z j)) f
      (𝓝 (overlap S x (later s x)).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp (Aligned.kernel h (Aligned.shift h p k) a)

lemma front_between {v : Tape ℤ} {r : ℤ} (u : Front N v) (m : Front N (move r v))
    (z : ℤ) (b : 0 ≤ z) (p : z ≤ r) : Front N (move z v) := by
  intro x e
  obtain ⟨w,g,rfl⟩ := List.mem_map.mp e
  have k := m (w.1+r,w.2) (List.mem_map.mpr ⟨w,g,rfl⟩)
  change 0 ≤ w.1+z ∧ w.1+z+(w.1+z) < _
  change 0 ≤ w.1+r ∧ w.1+r+(w.1+r) < _ at k
  exact ⟨add_nonneg (u w g).1 b,(add_le_add (add_le_add_right p _) (add_le_add_right p _)).trans_lt k.2⟩

lemma Visible.through (h : G.Visible f X) (d : G.Grows f) (p : 0 < t) (a : G.At f z t) :
    ∀ᶠ j in f, ∀ r : ℤ, 0 ≤ r → r ≤ z j → Front (G.box j) (move r (X j)) := by
  filter_upwards [Visible.front h,h a ((d.positive a p).mono fun _ q => q.le)] with _ b e
  exact front_between b e

end Grid

#print axioms Grid.Aligned.kernel
#print axioms Grid.Aligned.echo_zero
#print axioms Grid.Aligned.echo_move
#print axioms Grid.front_between
#print axioms Grid.Visible.through

end YMCS.Torus.WilsonLoop.Time
