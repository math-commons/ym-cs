import DepthBelow

/-! Keep the two extreme terms in Leibniz' rule explicit. Everything
else converges as soon as the lower derivatives have common limits. -/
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

def act (x : E → F →L[ℝ] G) (y : E → F) (z : E) := x z (y z)

def cross (x : E → F →L[ℝ] G) (y : E → F) (v : Fin n → E) :=
  dAt n (act x y) v - (x 0 (dAt n y v) + dAt n x v (y 0))

lemma cross_one {x : E → F →L[ℝ] G} {y : E → F} (a : ContDiffAt ℝ ω x 0)
    (b : ContDiffAt ℝ ω y 0) (v : Fin 1 → E) : cross x y v = 0 := by
  simp only [cross,dAt,iteratedFDeriv_one_apply]
  exact sub_eq_zero.mpr (first_apply a b _)

lemma cross_step {x : E → F →L[ℝ] G} {y : E → F} (a : ContDiffAt ℝ ω x 0)
    (b : ContDiffAt ℝ ω y 0) (v : Fin (n+1) → E) :
    let m := Fin.init v
    let w := v (Fin.last n)
    cross x y v = cross x (slope y w) m + cross (slope x w) y m +
      dAt n x m (slope y w 0) + slope x w 0 (dAt n y m) := by
  let w := v (Fin.last n)
  have e : slope (act x y) w =ᶠ[𝓝 0] act x (slope y w) + act (slope x w) y := by
    filter_upwards [a.eventually (by simp),b.eventually (by simp)] with z h k
    exact first_apply h k w
  have c : ContDiffAt ℝ n (act x (slope y w)) 0 :=
    (a.clm_apply (at_fixed b w)).of_le (by simp)
  have d : ContDiffAt ℝ n (act (slope x w) y) 0 :=
    ((at_fixed a w).clm_apply b).of_le (by simp)
  dsimp only [cross]
  rw [d_next (f := act x y) (a.clm_apply b),d_next a,d_next b,d_agree e]
  unfold dAt
  rw [iteratedFDeriv_add_apply c d,_root_.add_apply]
  unfold w
  abel

variable {x x' : ℕ → E → F →L[ℝ] G} {y y' : ℕ → E → F}

theorem cross_joint (a : SmoothAtZero x) (b : SmoothAtZero y)
    (a' : SmoothAtZero x') (b' : SmoothAtZero y')
    (s : Below n x x') (t : Below n y y') (hn : 1 ≤ n) (v : Fin n → E) :
    Joint (fun i => cross (x i) (y i) v) (fun i => cross (x' i) (y' i) v) := by
  induction n, hn using Nat.le_induction generalizing x x' y y' with
  | base =>
    exact (Joint.const 0).congr (fun i => (cross_one (a i) (b i) v).symm)
      (fun i => (cross_one (a' i) (b' i) v).symm)
  | succ n hn ih =>
    let w := v (Fin.last n)
    let m := Fin.init v
    have c := s.fixed a a' w
    have d := t.fixed b b' w
    have h := ih a (fun i => at_fixed (b i) w) a' (fun i => at_fixed (b' i) w)
      (s.weaken (Nat.le_succ _)) d m
    have k := ih (fun i => at_fixed (a i) w) b (fun i => at_fixed (a' i) w) b'
      c (t.weaken (Nat.le_succ _)) m
    exact (((h.add k).add ((s n (Nat.lt_succ_self _) m).apply (d.base hn))).add
      ((c.base hn).apply (t n (Nat.lt_succ_self _) m))).congr
        (fun i => (cross_step (a i) (b i) v).symm)
        (fun i => (cross_step (a' i) (b' i) v).symm)

theorem Below.act (a : SmoothAtZero x) (b : SmoothAtZero y)
    (a' : SmoothAtZero x') (b' : SmoothAtZero y')
    (s : Below n x x') (t : Below n y y') :
    Below n (fun i => act (x i) (y i)) (fun i => act (x' i) (y' i)) := by
  intro k hk v
  by_cases e : k = 0
  · subst k
    simpa only [dAt,iteratedFDeriv_zero_apply,Depth.act] using (s.base hk).apply (t.base hk)
  have q : 0 < n := by omega
  have r := cross_joint a b a' b' (s.weaken hk.le) (t.weaken hk.le) (by omega) v
  have u := ((s.base q).apply (t k hk v)).add ((s k hk v).apply (t.base q))
  exact (r.add u).congr (fun _ => sub_add_cancel _ _) (fun _ => sub_add_cancel _ _)

end YMCS.Variation.Depth
end
