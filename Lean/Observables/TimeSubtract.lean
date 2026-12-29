import TimeLogarithm

/-!
# The common subtraction cancels at every order from two onwards
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}

def adjust (B : ι → ℕ → ℝ) (C : ι → ℝ) (i : ι) (m : ℕ) := B i m - m*C i

lemma unchanged (A : ι → ℝ) (B D : ι → ℕ → ℝ) (C : ι → ℝ) (i : ι)
    (e : ∀ m, 2 ≤ m → D i m = adjust B C i m) (u : 2 ≤ r)
    (v : 2 ≤ m) : diffs A D r i m = diffs A B r i m := by
  induction r,u using Nat.le_induction generalizing m with
  | base =>
    have y (n : ℕ) (p : 2 ≤ n) :
        delta A D i n = delta A B i n + C i / A i := by
      rw [delta,down,e n p,e (n+1) (by omega),adjust,adjust,Nat.cast_add,Nat.cast_one,delta,down]
      ring
    change down _ (delta A D i) m = down _ (delta A B i) m
    rw [down,down,y m v,y (m+1) (by omega),add_sub_add_right_eq_sub]
  | succ r _ ih =>
    rw [diffs,diffs,delta,delta,down,down,ih v,ih (by omega : 2 ≤ m+1)]

lemma affine (y : ℝ) (u : 2 ≤ r) : iteratedDeriv r (fun t => t*y) x = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have h : deriv (fun t : ℝ => t*y) = fun _ => y := by
    funext t
    rw [deriv_mul_const_field,deriv_id'',one_mul]
  rw [iteratedDeriv_succ',h,iteratedDeriv_const,if_neg (by omega)]

lemma cancel (d : Smooth f) (c : ℝ) (u : 2 ≤ r) (p : 0 < t) :
    iteratedDeriv r (fun t => f t - t*c) t = iteratedDeriv r f t := by
  rw [iteratedDeriv_fun_sub (g:=fun t : ℝ => t*c) (n:=r) ((d t p).of_le le_top) (contDiffAt_id.mul contDiffAt_const),
    affine c u,sub_zero]

lemma adjusted (c : Tendsto C l (𝓝 x)) (w : movingLimit A l B f) :
    movingLimit A l (adjust B (fun i => A i * C i)) (fun t => f t - t*x) := by
  intro t p N h
  have z : Tendsto (fun i => A i * N i) l (𝓝 t) := h
  exact ((w t p N h).sub (z.mul c)).congr fun i => by unfold adjust;ring

#print axioms unchanged
#print axioms affine
#print axioms cancel
#print axioms adjusted

end YMCS.Marked.Stress.Time
