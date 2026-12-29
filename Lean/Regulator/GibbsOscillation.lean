import GibbsResponse
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X}
    {f h g : X → ℝ}

namespace Window
variable (w : Window ν S)
include w

lemma diff (c : Continuous f) (d : Continuous h) (e : Continuous g)
    {B : ℝ} (p : ∀ x ∈ S, |h x - g x| ≤ B) :
    |avg ν f h - avg ν f g| ≤ B := by
  rw [← w.sub c d e]
  exact (w.abs c (d.sub e)).trans ((w.mono c (d.sub e).abs continuous_const p).trans_eq
    (w.const c B))

lemma centered (c : Continuous f) (d : Continuous h) (e : Continuous g)
    (a b : ℝ) : cov ν f h g =
      cov ν f (fun x => h x - a) (fun x => g x - b) := by
  have l (h : X → ℝ) (d : Continuous h) (a : ℝ) :
      avg ν f (fun x => h x - a) = avg ν f h - a := by
    rw [w.sub c d continuous_const,w.const c]
  unfold cov
  have p (x) : (h x-a)*(g x-b) = (h x*g x - a*g x) - b*(h x-a) := by ring
  simp_rw [p]
  rw [w.sub c (by fun_prop) (by fun_prop),w.sub c (by fun_prop) (by fun_prop),
    avg_mul,avg_mul,l h d,l g e]
  ring

lemma square (c : Continuous f) (d : Continuous h) :
    avg ν f h ^ 2 ≤ avg ν f (fun x => h x ^ 2) := by
  let a := avg ν f h
  have p := w.mono (h := fun x => (2*a)*h x-a^2) (g := fun x => h x^2)
    c (by fun_prop) (by fun_prop) (fun x _ => by nlinarith only [sq_nonneg (h x - a)])
  rw [w.sub c (by fun_prop) continuous_const,avg_mul,w.const c] at p
  unfold a at p
  linarith only [p]

lemma estimate {a b B : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (c : Continuous f) (d : Continuous h) (e : Continuous g)
    {r : X → ℝ} (cr : Continuous r) (m : avg ν f (fun x => r x^2) ≤ B)
    {u v : ℝ} (p : ∀ x ∈ S, |h x - u| ≤ a*r x)
    (q : ∀ x ∈ S, |g x - v| ≤ b*r x) :
    |cov ν f h g| ≤ 2*B*a*b := by
  have one {Y : X → ℝ} (d : Continuous Y) {s : ℝ} (p : ∀ x ∈ S, |Y x| ≤ s * r x) :
      |avg ν f Y| ≤ s*avg ν f r :=
    (w.abs c d).trans ((w.mono c d.abs (continuous_const.mul cr) p).trans_eq
      (avg_mul ν f r s))
  have t := one (Y := fun x => h x-u) (by fun_prop) p
  have j := one (Y := fun x => g x-v) (by fun_prop) q
  have o := (mul_le_mul t j (abs_nonneg _) ((abs_nonneg _).trans t)).trans
    (show a*avg ν f r*(b*avg ν f r) ≤ a*b*B by
      rw [show a*avg ν f r*(b*avg ν f r) = a*b*(avg ν f r)^2 by ring]
      exact mul_le_mul_of_nonneg_left ((w.square c cr).trans m) (mul_nonneg pa pb))
  rw [w.centered c d e u v,cov]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have z : |avg ν f (fun x => (h x-u)*(g x-v))| ≤ a*b*B := by
    refine (w.abs c (by fun_prop)).trans ?_
    refine (w.mono (g := fun x => (a*b)*r x^2) c (by fun_prop) (by fun_prop) ?_).trans ?_
    · intro x hx
      rw [abs_mul]
      exact (mul_le_mul (p x hx) (q x hx) (abs_nonneg _) ((abs_nonneg _).trans
        (p x hx))).trans_eq (by ring)
    · rw [avg_mul]
      exact mul_le_mul_of_nonneg_left m (mul_nonneg pa pb)
  linarith only [z,o]

lemma bounded {a b : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (c : Continuous f) (d : Continuous h) (e : Continuous g)
    {u v : ℝ} (p : ∀ x ∈ S, |h x - u| ≤ a)
    (q : ∀ x ∈ S, |g x - v| ≤ b) :
    |cov ν f h g| ≤ 2*a*b := by
  simpa only [mul_one] using w.estimate (r := fun _ => 1) (B := 1) (u := u) (v := v)
    pa pb c d e continuous_const (by rw [w.const c]; norm_num)
    (by simpa only [mul_one]) (by simpa only [mul_one])
end Window

end YMCS.Gibbs
end
