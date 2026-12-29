import DepthChain

/-! Triangular dependence for all derivative orders. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace YMCS.Variation.Depth
variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {n p : ℕ}
variable {x x' : ℕ → F → G} {y y' : ℕ → E → F}

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

lemma rest_from_outer (a : SmoothAtZero x) (b : SmoothAtZero y)
    (a' : SmoothAtZero x') (b' : SmoothAtZero y')
    (z : Origin y) (z' : Origin y') (s : Below (n+1) x x') (t : Below (n+1) y y')
    (h : 1 ≤ n) (v : Fin (n+1) → E)
    (u : Joint (fun i => outerRest (D₁ (x i)) (y i) (Fin.init v))
      (fun i => outerRest (D₁ (x' i)) (y' i) (Fin.init v))) :
    Joint (fun i => rest (x i) (y i) v) (fun i => rest (x' i) (y' i) v) := by
  let w := v (Fin.last n)
  have d := Below.comp (smooth_d a) b (smooth_d a') b' z z' s.derivative (t.weaken (Nat.le_succ _))
  have r := cross_joint (smooth_comp (smooth_d a) b z) (smooth_slope b w)
    (smooth_comp (smooth_d a') b' z') (smooth_slope b' w) d (t.fixed b b' w) h (Fin.init v)
  exact (r.add (u.apply ((t.derivative.base h).apply (Joint.const w)))).congr
    (fun i => (rest_step (a i) (b i) (z i) v).symm)
    (fun i => (rest_step (a' i) (b' i) (z' i) v).symm)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
lemma outer_one {f : F → G} {g : E → F} (a : ContDiffAt ℝ ω f 0)
    (b : ContDiffAt ℝ ω g 0) (z : g 0 = 0) (v : Fin 1 → E) : outerRest f g v = 0 := by
  have k : ContDiffAt ℝ ω f (g 0) := by rw [z]; exact a
  simpa only [outerRest,dAt,iteratedFDeriv_one_apply,Function.comp_apply,sub_eq_zero,z]
    using comp₁ b k (v 0)

theorem outer_joint (a : SmoothAtZero x) (b : SmoothAtZero y)
    (a' : SmoothAtZero x') (b' : SmoothAtZero y')
    (z : Origin y) (z' : Origin y') (s : Below n x x') (t : Below (n+1) y y')
    (h : 1 ≤ n) (v : Fin n → E) :
    Joint (fun i => outerRest (x i) (y i) v) (fun i => outerRest (x' i) (y' i) v) := by
  induction n, h using Nat.le_induction generalizing G with
  | base =>
    exact (Joint.const 0).congr (fun i => (outer_one (a i) (b i) (z i) v).symm)
      (fun i => (outer_one (a' i) (b' i) (z' i) v).symm)
  | succ n hn ih =>
    have w := t.weaken (Nat.le_succ _)
    have m := ih (smooth_d a) (smooth_d a') s.derivative w (Fin.init v)
    have r := rest_from_outer a b a' b' z z' s w hn v m
    have q := (s.derivative.base hn).apply (t (n+1) (Nat.lt_succ_self _) v)
    exact (r.add q).congr (fun _ => sub_add_cancel _ _) (fun _ => sub_add_cancel _ _)

theorem rest_joint (a : SmoothAtZero x) (b : SmoothAtZero y)
    (a' : SmoothAtZero x') (b' : SmoothAtZero y')
    (z : Origin y) (z' : Origin y') (s : Below n x x') (t : Below n y y')
    (h : 2 ≤ n) (v : Fin n → E) :
    Joint (fun i => rest (x i) (y i) v) (fun i => rest (x' i) (y' i) v) := by
  cases n with
  | zero => omega
  | succ n =>
    exact rest_from_outer a b a' b' z z' s t (by omega) v
      (outer_joint (smooth_d a) b (smooth_d a') b' z z' s.derivative t (by omega) _)

end YMCS.Variation.Depth
end
