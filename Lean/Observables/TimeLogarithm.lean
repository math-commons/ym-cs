import TimeRatioLimit

/-!
# All order divided differences of the logarithm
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

lemma unroll (a : Fine A l) (B : ι → ℕ → ℝ) (n : ℕ) (i : ι) (m : ℕ) :
    dslope log 1 (raised A B n i m) * ratio A B n i m = diffs A B n i m := by
  have e : log (raised A B n i m) = A i^n * diffs A B n i m := log_exp _
  have p := pow_pos (a.1 i) n
  by_cases y : raised A B n i m = 1
  · rw [y,log_one] at e
    have d := (mul_eq_zero.mp e.symm).resolve_left p.ne'
    rw [ratio,y,sub_self,zero_div,mul_zero,d]
  rw [dslope_of_ne _ y,slope_def_field,ratio,e,log_one,sub_zero]
  have z := sub_ne_zero.mpr y
  field_simp

lemma unpack (a : Fine A l) (v : 0 < n)
    (h : All A l (ratio A B n) g) : movingLimit A l (diffs A B n) g := by
  intro t p N u
  have z := (raised_limit a v h 0).zero t p N u
  have e := (continuousAt_dslope_same.mpr
    (hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)).differentiableAt).tendsto.comp z
  rw [dslope_same,(hasDerivAt_log (one_ne_zero : (1:ℝ) ≠ 0)).deriv,inv_one] at e
  have d := e.mul ((h 0).zero t p N u)
  rw [one_mul] at d
  exact d.congr fun i => unroll a B n i (N i)

lemma signs_eq (f : ℝ → ℝ) (n : ℕ) :
    signs f n = fun t => (-1:ℝ)^n * iteratedDeriv n f t := by
  induction n with
  | zero => simp [signs]
  | succ n ih =>
    funext t
    rw [signs,negD,ih,deriv_const_mul_field,iteratedDeriv_succ,pow_succ]
    ring

theorem log_orders (a : Fine A l) (d : Smooth f) (w : movingLimit A l B f)
    (z : ∀ᶠ i in l, Positive (fun m => exp (B i m))) (n : ℕ) :
    movingLimit A l (diffs A B n) (fun t => (-1:ℝ)^n * iteratedDeriv n f t) := by
  rw [← signs_eq]
  rcases n.eq_zero_or_pos with i|i
  · subst n; exact w
  have e : All A l (fun i m => exp (B i m)) (fun t => exp (f t)) :=
    complete a z (fun t p N h => (w t p N h).rexp) (fun t p => (d t p).exp)
  exact unpack a i (ratios a d e i)

#print axioms unroll
#print axioms unpack
#print axioms signs_eq
#print axioms log_orders

end YMCS.Marked.Stress.Time
