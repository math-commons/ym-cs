import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Pressure cost of rounding strip counts at a fixed cutoff

Lengths are measured in units of one cell. Pressures include one
cell volume. n denotes the log thermal count. The proof works at n=0.
-/

namespace YMCS.StripPrice
noncomputable section

variable {s t u q n : ℝ}

def g (s : ℝ) := 1 - 1/s

lemma nonneg (h : 2 ≤ s) : 0 ≤ g s := by
  have hs : 0 < s := by linarith
  rw [g,sub_nonneg,div_le_iff₀ hs]
  linarith

lemma at_most (h : 2 ≤ s) : g s ≤ 1 :=
  sub_le_self _ (div_nonneg (by norm_num) (by linarith))

/-- A secant of log Z, divided by the appropriate volumes. Here
p1, pq, ps are pressures at lengths 1, q, s with fixed spectators. -/
theorem secant {p1 pq ps p : ℝ} (hq : 2 ≤ q) (hs : q ≤ s)
    (small : p1 ≤ p)
    (convex : (s-1)*q*pq ≤ (s-q)*p1 + (q-1)*s*ps) :
    pq-ps ≤ (s-q)/(s*(q-1)) * (p-pq) := by
  have h : 0 < s*(q-1) := mul_pos (by linarith) (by linarith)
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  linarith [mul_le_mul_of_nonneg_left small (sub_nonneg.mpr hs)]

/-- A single increase starting at length two. -/
theorem stretch {d d₂ B : ℝ} (hs : 2 ≤ s) (h2 : d₂ ≤ B)
    (sec : d-d₂ ≤ (s-2)/(s*(2-1))*d₂) :
    d ≤ 2*g s*B := by
  have h : 0 < s := by linarith
  have comp : 1+(s-2)/(s*(2-1)) = 2*g s := by unfold g; field_simp; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (by
    have := nonneg hs
    positivity : 0 ≤ 2*g s))
  rw [← comp]
  linarith

def weight (s q : ℝ) := q*(q+2-s)/(2*s)

theorem interpolation (hq : 2 ≤ q) (h : q ≤ s) (h' : s ≤ q+2) :
    0 ≤ weight s q ∧ weight s q ≤ 1 ∧
    1/s = weight s q / q + (1-weight s q) / (q+2) := by
  have hs : 0 < s := by linarith
  have hp : 0 < q := by linarith
  have hg : 0 ≤ q+2-s := by linarith
  unfold weight
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · field_simp
    ring

/-- d is the target deficit and a, b are deficits at the lower
and upper even counts. B contains the two spectator factors. -/
theorem price {d a b B : ℝ} (hq : 2 ≤ q) (lo : q ≤ s) (hi : s ≤ q+2)
    (hn : 0 ≤ B) (lower : a ≤ g q * B)
    (sec : d - a ≤ (s-q)/(s*(q-1))*a) (mono : d ≤ b) :
    weight s q * (d-a) + (1-weight s q)*(d-b) ≤ B/(2*s^2) := by
  obtain ⟨h1,h2,_⟩ := interpolation hq lo hi
  have hs : 0 < s := by linarith
  have hq' : 0 < q := by linarith
  have hr : 0 < q-1 := by linarith
  have hh : 0 ≤ s-q := by linarith
  have upper := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h2) (sub_nonpos.mpr mono)
  refine (add_le_of_nonpos_right upper).trans ?_
  have bd := sec.trans (mul_le_mul_of_nonneg_left lower (by positivity))
  refine (mul_le_mul_of_nonneg_left bd h1).trans ?_
  calc
    _ = (s-q)*(q+2-s)*B/(2*s^2) := by
      unfold weight g
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_of_le_one_left hn (by nlinarith [sq_nonneg (s-q-1)])

/-- Apply the pressure price with the two transverse sides a,b.
The factor d is the inverse product of previously chosen counts. -/
theorem axis {a b d : ℝ} {δ δ₀ δ₁ : ℝ}
    (hq : 2 ≤ q) (lo : q ≤ s) (hi : s ≤ q+2)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : 0 ≤ n) (hd : 0 ≤ d)
    (lower : δ₀ ≤ g q * (g a * g b * n))
    (sec : δ - δ₀ ≤ (s-q)/(s*(q-1))*δ₀) (mono : δ ≤ δ₁) :
    d*a*b*(weight s q * (δ-δ₀) + (1-weight s q)*(δ-δ₁)) ≤
    d*(a-1)*(b-1)*n/(2*s^2) := by
  have x : 0 < a := by linarith
  have y : 0 < b := by linarith
  have z : 0 < s := by linarith
  have h := price hq lo hi (mul_nonneg (mul_nonneg (nonneg ha) (nonneg hb)) hn)
    lower sec mono
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ d*a*b)).trans ?_
  apply le_of_eq
  unfold g
  field_simp

/-- The total over one retained cell. The first even choice m
does not have to agree between strips. The second one is already
accounted for by monotonicity in the bound for the final array. -/
theorem three_axes {m x y z : ℝ} (hu : 2 ≤ u) (ht : u ≤ t) (hs : t ≤ s)
    (hm : 2 ≤ m) (hn : 0 ≤ n)
    (one : x ≤ 1*(t-1)*(u-1)*n/(2*s^2))
    (two : y ≤ (1/m)*(m-1)*(u-1)*n/(2*t^2))
    (last : z ≤ g u*n - n/8) :
    x + y + z ≤ 11/8 * n := by
  have hs' : 0 < s := by linarith
  have ht' : 0 < t := by linarith
  have hu' : 0 < u := by linarith
  have hm' : 0 < m := by linarith
  have first : x ≤ n/2 := by
    refine one.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have sq : (t-1)*(u-1) ≤ s^2 := by
      rw [sq]
      exact mul_le_mul (by linarith) (by linarith) (by linarith) hs'.le
    linarith [mul_le_mul_of_nonneg_right sq hn]
  have second : y ≤ n/(2*u) := by
    refine two.trans ?_
    have le : (1/m)*(m-1) ≤ 1 := by field_simp; linarith
    have bnd : (1/m)*(m-1)*(u-1) ≤ u :=
      (mul_le_of_le_one_left (by linarith : 0 ≤ u-1) le).trans (by linarith)
    have small : ((1/m)*(m-1)*(u-1))*u ≤ t^2 :=
      (mul_le_mul_of_nonneg_right bnd hu'.le).trans (by nlinarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_right small hn]
  have eq : g u*n = n - 2 * (n/(2*u)) := by unfold g; field_simp
  have nv : 0 ≤ n/(2*u) := by positivity
  linarith

/-- The use of a maximum of normalized factors for a single strip
preserves one branch in subsequent directions. This is the logarithmic
inequality after Schatten interpolation for nonzero norms. -/
theorem choose {wt A B X Y : ℝ} (l : 0 ≤ wt) (r : wt ≤ 1) :
    wt*(A+X)+(1-wt)*(B+Y) ≤ max A B + (wt*X+(1-wt)*Y) := by
  have a := mul_le_mul_of_nonneg_left (le_max_left A B) l
  have b := mul_le_mul_of_nonneg_left (le_max_right A B) (sub_nonneg.mpr r)
  linarith

end

end YMCS.StripPrice
