import PeriodicMoment
/-!
# An exponential envelope supplies all four convolution estimates
-/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical
namespace YMCS.CloverTail.Spatial
open Convolution
open YMCS.Torus
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum (gap)
open YMCS.Ward.Path (offset locate)
variable {N : Shape}

variable {s t A c B : ℝ} {x y : Site N} {F G : Site N → ℝ}

def Decays (A c s : ℝ) (x : Site N) (F : Site N → ℝ) :=
  ∀ i, |F i| ≤ A/s^3 * exp (-c * (gap x i / s))

def unitCap (A c : ℝ) := 2 * A * envelope c
def unitMass (A c : ℝ) := unitCap A c * lattice (c/2)
lemma cap_pos (ha : 0 < A) (hc : 0 < c) : 0 < unitCap A c :=
  mul_pos (by positivity) (envelope_pos hc)
lemma mass_pos (ha : 0 < A) (hc : 0 < c) : 0 < unitMass A c :=
  mul_pos (cap_pos ha hc) (lattice_pos (by positivity))

lemma nonneg (i j : Site N) : 0 ≤ gap i j := dist_nonneg
lemma symm (i j : Site N) : gap i j = gap j i := dist_comm _ _
lemma tri (i j k : Site N) : gap i k ≤ gap i j + gap j k := dist_triangle _ _ _

variable (ha : 0 < A) (hc : 0 < c) (hs : 1 ≤ s) (h : s ≤ t)
include ha hc hs h

theorem Decays.weighted (d : Decays A c s x F) (i : Site N) :
    |F i| * weight order t (gap x i) * (1 + √(gap x i / s)) ≤
      unitCap A c / s^3 * exp (-(c/2)*(gap x i / s)) := by
  have p : 0 < s := by linarith
  have u := nonneg x i
  have v := div_nonneg u p.le
  have w : weight order t (gap x i) ≤ (1 + gap x i / s)^order := by
    unfold weight
    exact Real.rpow_le_rpow (by have := p.trans_le h; positivity)
      (by gcongr) order_pos.le
  let r := gap x i / s
  calc
    _ ≤ A/s^3 * exp (-c*r) * ((1+r)^order * (1+√r)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (d i) w (weight_pos (p.trans_le h) u).le (by positivity)) (by positivity)
    _ ≤ A/s^3 * exp (-c*r) * (2 * (1+r)^4) :=
      mul_le_mul_of_nonneg_left (gain v) (by positivity)
    _ = 2*A/s^3 * (exp (-c*r) * (1+r)^4) := by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (polynomial hc v) (show 0 ≤ 2*A/s^3 by positivity)).trans_eq ?_
      unfold unitCap
      ring

theorem Decays.summed (d : Decays A c s x F) :
    ∑ i, |F i| * weight order t (gap x i) * (1 + √(gap x i / s)) ≤ unitMass A c := by
  have p : 0 < s := by linarith
  refine (sum_le_sum (fun i _ => d.weighted ha hc hs h i)).trans ?_
  rw [← mul_sum]
  have f := exp_sum x hs (show 0 < c/2 by positivity)
  refine (mul_le_mul_of_nonneg_left f (div_nonneg (cap_pos ha hc).le
    (by positivity : 0 ≤ s^3))).trans_eq ?_
  unfold unitMass
  field_simp

theorem Decays.moment (d : Decays A c s x F) (hb : 0 ≤ B) :
    ∑ i, |F i| * (B * √(gap x i)) * weight order t (gap x i) ≤
      B * √s * unitMass A c := by
  have p : 0 < s := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (d.summed ha hc hs h) (mul_nonneg hb (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  have e : √(gap x i) = √s * √(gap x i / s) := by
    rw [← Real.sqrt_mul p.le,mul_div_cancel₀ _ p.ne']
  have w := (weight_pos (p:=order) (p.trans_le h) (nonneg x i)).le
  rw [e]
  have z := mul_nonneg (mul_nonneg (abs_nonneg (F i)) w) (mul_nonneg hb (Real.sqrt_nonneg s))
  linarith only [z]

omit h in
theorem Decays.mass (d : Decays A c s x F) :
    ∑ i, |F i| * weight order s (gap i x) ≤ unitMass A c := by
  have p : 0 < s := by linarith
  refine le_trans (sum_le_sum (fun i _ => ?_)) (d.summed ha hc hs le_rfl)
  rw [symm i x]
  exact le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (weight_pos p (nonneg _ _)).le)
    (by simp)

omit h in
theorem Decays.cap (d : Decays A c s x F) (i : Site N) :
    |F i| * weight order s (gap i x) ≤ unitCap A c / s^3 := by
  have p : 0 < s := by linarith
  rw [symm i x]
  refine (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (weight_pos p (nonneg _ _)).le)
    (by simp : 1 ≤ 1+√(gap x i / s))).trans ((d.weighted ha hc hs le_rfl i).trans ?_)
  exact mul_le_of_le_one_right (div_nonneg (cap_pos ha hc).le (by positivity))
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (div_nonneg (nonneg _ _) p.le)))

#print axioms Decays.cap
#print axioms Decays.mass
#print axioms Decays.moment

end YMCS.CloverTail.Spatial
end
