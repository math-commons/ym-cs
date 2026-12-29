import SpanExponent
/-!
# One deficit threshold pays for every pinning and interpolation error
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

def allowance (r m : ℕ) : ℝ := FiveBox.tiny / (17500*price m (spanAt r)^2*((r:ℝ)+1))

lemma prices (k : 0 < m) (n : 0 ≤ ε) (h : ε ≤ allowance r m) :
    512*(3*ε)*(8*((r:ℝ)+1)) ≤ 1 ∧ 1203*ε ≤ 1/2 ∧
    price m (spanAt r)^2 * (7*(2500*((r:ℝ)+1)*ε)) ≤ FiveBox.tiny := by
  have w : 1 ≤ price m (spanAt r)^2 := one_le_pow₀ (one_price k _)
  have v : (1:ℝ) ≤ (r:ℝ)+1 := by simp
  have p := (le_div_iff₀ (show 0 < 17500*price m (spanAt r)^2*((r:ℝ)+1)
    from mul_pos (mul_pos (by norm_num) (one_pos.trans_le w)) (one_pos.trans_le v))).mp h
  refine ⟨?_,?_,by linarith only [p]⟩
  all_goals
    have a := le_mul_of_one_le_left (mul_nonneg n (zero_le_one.trans v)) w
    have b := le_mul_of_one_le_right n v
    unfold FiveBox.tiny at p
    linarith only [a,b,p,n]

structure Two (F : Logs) (r m c : ℕ) : Prop where
  count : exp (number F (3*m)) ≤ (r:ℝ)+1/8
  size : delta F (3*m) c ≤ allowance r m

theorem Two.pass (h : Two (B.logs l j) r m c) (k : 0 < m) (g : c+c=3*m+1)
    (v : mesh r (3*m) ≤ steps B j (3*m)) :
    Pass (B.logs l j) r := by
  have d : 3 ≤ 3*m := by omega
  have n := span_nonneg B l j d g
  obtain ⟨a,b,t⟩ := prices k n h.size
  have w := corners (aligned B l j d g h.count a v) (B.rotation l j) d n
  have u := base B l j d g
  let F := B.logs l j
  let C := number F (3*m)
  let ε := delta F (3*m) c
  have count : exp (C-602*ε) ≤ (r:ℝ)+1/8 :=
    (exp_le_exp.mpr (sub_le_self C (mul_nonneg (by norm_num) n))).trans h.count
  refine ⟨m,c,pressure F (3*m) C,exp (C-602*ε),2500*((r:ℝ)+1)*ε,
    k,g,floor u b,count,?_,t,?_,?_⟩
  · exact mul_nonneg (by positivity) n
  · exact ⟨upper (abs_le.mp w.a).2 h.count n b,upper (abs_le.mp w.b).2 h.count n b,
      upper (abs_le.mp w.d).2 h.count n b,upper (abs_le.mp w.e).2 h.count n b⟩
  exact exp_le_exp.mpr (at_center w g n)

#print axioms prices
#print axioms Two.pass

end YMCS.Marked.FiniteLevel.WindowTest
