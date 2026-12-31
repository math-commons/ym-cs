import PeriodLimit
/-!
# Symmetric representatives of the two clover multipliers
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

def filt (x : ℝ) := 1 - x/4
def avg (x y : ℝ) := (x * filt y + y * filt x)/2
def evenLine (N n : ℕ) (x y : ℝ) :=
  n * avg x y * (1+(x+y)/4) * green (x+y) N n
def oddLine (N n : ℕ) (x y : ℝ) := filt x * filt y * Odd.gradient (x+y) N n
def line (b : Bool) := if b then oddLine else evenLine
def input (b : Bool) (N n : ℕ) (k : Pair) := line b N n (freq N k.1) (freq N k.2)
def plane (b : Bool) (a : Pair) := step a.1 (side a) (input b (side a) a.2)
def target (b : Bool) (r : ℝ) := if b then exp (-r)/2 else r*exp (-r)/4

lemma avg_limit (x : Plane) :
    Tendsto (fun a => (a.2:ℝ)^2 * avg (f0 x a) (f1 x a)) atTop (𝓝 (R x ^ 2 / 2)) := by
  have f : Dispersion (f0 x) (2*π*x 0) := f0_limit x
  have g : Dispersion (f1 x) (2*π*x 1) := f1_limit x
  have v := (((f0_limit x).mul ((g.vanishes.div_const 4).const_sub 1)).add
    ((f1_limit x).mul ((f.vanishes.div_const 4).const_sub 1))).div_const 2
  have p : 0 ≤ base x := by unfold base; positivity
  rw [zero_div,sub_zero,mul_one,mul_one] at v
  rw [R,mul_pow,Real.sq_sqrt p,base,mul_add,← mul_pow,← mul_pow]
  refine v.congr' ?_
  filter_upwards with a
  simp only [avg,filt]
  ring

lemma even_limit {x : Plane} (hx : x ≠ 0) :
    Tendsto (fun a => evenLine (side a) a.2 (f0 x a) (f1 x a)) atTop
      (𝓝 (R x * exp (-R x)/4)) := by
  have d : Dispersion (fun a => f0 x a + f1 x a) (R x) := mass_limit x
  have h := R_pos hx
  have v := ((avg_limit x).mul ((d.vanishes.div_const 4).const_add 1)).mul (d.kernel_limit h)
  rw [show R x ^ 2 / 2 * (1 + 0 / 4) * (exp (-R x)/(2 * R x)) =
    R x * exp (-R x)/4 by field_simp; ring] at v
  refine v.congr' ?_
  filter_upwards [second.eventually (eventually_gt_atTop 0)] with a ha
  have p : 0 < (a.2:ℝ) := by exact_mod_cast ha
  unfold evenLine
  field_simp

lemma odd_limit {x : Plane} (hx : x ≠ 0) :
    Tendsto (fun a => oddLine (side a) a.2 (f0 x a) (f1 x a)) atTop
      (𝓝 (exp (-R x)/2)) := by
  have f : Dispersion (f0 x) (2*π*x 0) := f0_limit x
  have g : Dispersion (f1 x) (2*π*x 1) := f1_limit x
  have d : Dispersion (fun a => f0 x a + f1 x a) (R x) := mass_limit x
  have v := (((f.vanishes.div_const 4).const_sub 1).mul
    ((g.vanishes.div_const 4).const_sub 1)).mul (d.gradient_limit (R_pos hx))
  rw [zero_div,sub_zero,one_mul,one_mul] at v
  exact v

theorem plane_limit (b : Bool) {x : Plane} (hx : x ≠ 0) :
    Tendsto (fun a => plane b a x) atTop (𝓝 (target b (R x))) := by
  have h : Tendsto (fun a => input b (side a) a.2 (cell x a)) atTop (𝓝 (target b (R x))) := by
    cases b
    · exact even_limit hx
    · exact odd_limit hx
  refine h.congr' ?_
  filter_upwards [both,selected x] with a ha h
  exact (step_eq (by omega : 0 < a.1) _ h.1 h.2).symm

#print axioms plane_limit

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
