import WickCluster

/-!
# The four-pair Wick prediction in the reflected square geometry
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
variable {m : ℕ} {R X Y t : ℝ}

def square : Layout 4 := ![(1,1),(1,-1),(-1,1),(-1,-1)]

lemma square_inj : Function.Injective square := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [square] at h

def octet (R : ℝ) := |prediction square R|

def root (R : ℝ) := √(√(octet R))

theorem octet_limit : Tendsto octet atTop (𝓝 (coefficient^4)) := by
  have t := (spatial square_inj).abs
  rwa [abs_of_nonneg (show 0 ≤ coefficient^4 by positivity)] at t

theorem root_limit : Tendsto root atTop (𝓝 coefficient) := by
  have t := octet_limit.sqrt.sqrt
  rw [show 4=2*2 by decide,pow_mul,Real.sqrt_sq (sq_nonneg _),Real.sqrt_sq coefficient_pos.le] at t
  exact t

lemma explicit : coefficient = 3/(16*π^2) := by
  rw [coefficient,strength,div_pow,one_pow,mul_pow]
  ring

#print axioms square_inj
#print axioms octet_limit
#print axioms root_limit
#print axioms explicit

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
