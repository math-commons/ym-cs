import LoopTimeQuadrature
/-!
# A single-link Rayleigh quotient equals an average of third differences
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace UnitTime

variable (g : ℤ → ℂ) (u : ℕ)

def jump (u : ℕ) (g : ℤ → ℂ) (r : ℤ) := g r - g (r+u)

def bend (u : ℕ) (g : ℤ → ℂ) := jump u (jump u g)

/-- The finite two-slab norm form at an additional delay d in lattice links. -/
def gram (u : ℕ) (g : ℤ → ℂ) (d : ℤ) :=
  mean u fun r => mean u fun s => bend u g (r+s+d)

/-- The rescaled one-step change of the Gram form. -/
def energy (u : ℕ) (g : ℤ → ℂ) := (u:ℂ) * (gram u g 0 - gram u g 1)

lemma mean_sub (f h : ℤ → ℂ) :
    mean u f - mean u h = mean u (fun r => f r - h r) := by
  simp only [mean,Finset.sum_sub_distrib,mul_sub]

lemma mean_mul (f : ℤ → ℂ) (a : ℂ) : a * mean u f = mean u (fun r => a * f r) := by
  simp only [mean,← Finset.mul_sum]
  ring

lemma gram_zero : gram u g 0 = mean u (fun r => mean u fun s => bend u g (r+s)) := by
  simp [gram]

lemma telescope (r : ℤ) :
    (u:ℂ) * mean u (fun s => g (r+s) - g (r+s+1)) = jump u g r := by
  by_cases h : u = 0
  · simp [h,jump]
  have a := Finset.sum_range_sub' (fun s : ℕ => g (r+s)) u
  simp only [Nat.cast_add,Nat.cast_one,← add_assoc,Nat.cast_zero,add_zero] at a
  rw [mean,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast h),one_mul,a,jump]

theorem energy_average : energy u g = mean u (jump u (bend u g)) := by
  rw [energy,gram_zero,gram,mean_sub,mean_mul]
  apply congrArg (mean u)
  funext r
  rw [mean_sub,telescope]

lemma mean_bound {C : ℝ} (p : 0 ≤ C) (h : ∀ r, ‖g r‖ ≤ C) : ‖mean u g‖ ≤ C := by
  by_cases e : u = 0
  · simp [mean,e,p]
  rw [mean,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀
    (by positivity : 0 < (u:ℝ))]
  calc
    _ ≤ ∑ r ∈ range u, ‖g r‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range u, C := sum_le_sum fun r _ => h r
    _ = _ := by simp

lemma jump_bound {C : ℝ} (h : ∀ r, ‖g r‖ ≤ C) (r : ℤ) : ‖jump u g r‖ ≤ 2*C := by
  rw [jump,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))

lemma bend_bound {C : ℝ} (h : ∀ r, ‖g r‖ ≤ C) (r : ℤ) : ‖bend u g r‖ ≤ 4*C :=
  (jump_bound _ u (jump_bound g u h) r).trans_eq (by ring)

lemma gram_bound {C : ℝ} (p : 0 ≤ C) (h : ∀ r, ‖g r‖ ≤ C) (d : ℤ) :
    ‖gram u g d‖ ≤ 4*C :=
  mean_bound _ _ (by positivity) fun _ => mean_bound _ _ (by positivity) fun _ => bend_bound g u h _

lemma energy_bound {C : ℝ} (p : 0 ≤ C) (h : ∀ r, ‖g r‖ ≤ C) : ‖energy u g‖ ≤ 8*C := by
  rw [energy_average]
  exact mean_bound _ _ (by positivity) fun r =>
    (jump_bound _ u (bend_bound g u h) r).trans_eq (by ring)

end UnitTime

#print axioms UnitTime.mean_sub
#print axioms UnitTime.mean_mul
#print axioms UnitTime.gram_zero
#print axioms UnitTime.telescope
#print axioms UnitTime.energy_average
#print axioms UnitTime.mean_bound
#print axioms UnitTime.jump_bound
#print axioms UnitTime.bend_bound
#print axioms UnitTime.gram_bound
#print axioms UnitTime.energy_bound

end YMCS.Torus.WilsonLoop.Time
