import CloverResponseDifferentiate
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! The curvature of the reference-subtracted pressure and the exact cost for passing from a secant to the derivative. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}

def excessVar (r : Mesh 1) (k : ℤ) (t : ℝ) :=
  variance r.sides k (beta 1 r.a * t) -
    volumeRatio r * variance (cube r.ref) k (beta 1 r.a * t)

def bend (r : Mesh 1) (k : ℤ) (t : ℝ) :=
  (beta 1 r.a)^2 * excessVar r k t

theorem bend_deriv (r : Mesh 1) (k : ℤ) (p : 0 < t) :
    HasDerivAt (drive r k) (bend r k t) t := by
  have d (N : Shape) : HasDerivAt (fun u => beta 1 r.a * slope N k (beta 1 r.a * u))
      ((beta 1 r.a)^2 * variance N k (beta 1 r.a * t)) t := by
    have z := (slope_deriv N k (mul_pos (beta_pos r) p).le).comp t
      ((hasDerivAt_id' t).const_mul (beta 1 r.a))
    convert z.const_mul (beta 1 r.a) using 1 <;> first | rfl | ring
  unfold drive bend excessVar
  convert (d r.sides).sub ((d (cube r.ref)).const_mul (volumeRatio r)) using 1 <;> first | rfl | ring

lemma secant_point (r : Mesh 1) (k : ℤ) (e : 1 < u) :
    ∃ t ∈ Set.Ioo 1 u, drive r k t = (∫ x in (1:ℝ)..u, drive r k x) / (u-1) := by
  rw [interval r k one_pos (zero_lt_one.trans e)]
  exact exists_hasDerivAt_eq_slope (balance r k) (drive r k) e
    (fun _ b => (differential r k (zero_lt_one.trans_le b.1)).continuousAt.continuousWithinAt)
    (fun _ b => differential r k (zero_lt_one.trans b.1))

lemma secant_dist (r : Mesh 1) (k : ℤ) (e : 1 < u) {C : ℝ}
    (q : 0 ≤ C) (b : ∀ t ∈ Set.Ioo 1 u, |bend r k t| ≤ C) :
    dist (drive r k 1) ((∫ x in (1:ℝ)..u, drive r k x)/(u-1)) ≤ C * (u-1) := by
  obtain ⟨s,m,h⟩ := secant_point r k e
  obtain ⟨t,l,z⟩ := exists_hasDerivAt_eq_slope (drive r k) (bend r k) m.1
    (fun _ a => (drive_cont r k (zero_lt_one.trans_le a.1)).continuousWithinAt)
    (fun _ a => bend_deriv r k (zero_lt_one.trans a.1))
  have g := b t ⟨l.1,l.2.trans m.2⟩
  have p := sub_pos.mpr m.1
  rw [z,abs_div,abs_of_pos p,div_le_iff₀ p] at g
  rw [← h,Real.dist_eq,abs_sub_comm]
  exact g.trans (mul_le_mul_of_nonneg_left (sub_le_sub m.2.le (le_refl 1)) q)

end YMCS.Marked.Replicas
end
