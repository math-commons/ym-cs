import LoopStepQuadratic
/-!
# The dyadic fan recursion implies a fourth logarithmic power for the deficit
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

namespace Step
open Reference Vacuum.Forest

namespace Fan
open Real

def Rule (g : ℕ → ℝ) (c : ℝ) (j : ℕ) : Prop :=
  ∃ h < j, let w := (√2:ℝ)^(j-h)
           (j:ℝ)+1 ≤ w ∧ w ≤ 2*((j:ℝ)+1) ∧ (h:ℝ)+8*c ≤ j ∧
           g j ≤ max (g (j-1)) ((1+c/w^2) * g h +
             c * (∑ a ∈ range (h+1), (√2:ℝ)^a / (√2:ℝ)^j * g a) + c*√(w^2+j))

theorem barrier {g : ℕ → ℝ} {c B : ℝ} (k : 0 ≤ c) (p : 1 ≤ B) {J : ℕ}
    (rows : ∀ j ≤ J, g j ≤ B*((j:ℝ)+1)^2 ∨ Rule g c j) :
    ∀ j ≤ J, g j ≤ B*((j:ℝ)+1)^2 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro y
    rcases rows j y with a|⟨h,r,u,t,l,b⟩
    · exact a
    refine b.trans (max_le ?_ ?_)
    · exact (ih (j-1) (by omega) (by omega)).trans <|
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show j-1+1 ≤ j+1 by omega)) _) (by linarith)
    have z := weighted (g:=g) r.le (b:=B*((h:ℝ)+1)^2) (mul_nonneg (zero_le_one.trans p) (sq_nonneg _))
      (fun n a => (ih n (by omega) (by omega)).trans <|
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by exact_mod_cast (show n+1 ≤ h+1 by omega)) _) (by linarith))
    simpa only [add_sub_cancel_right] using
      lift (x:=(j:ℝ)+1) (y:=(h:ℝ)+1) (by simp) (by positivity) u t p k
        (by linarith) (ih h r (by omega)) _ z

theorem deficit {β D B g : ℝ} (p : 0 < β) (q : 0 ≤ D) {j : ℕ}
    (d : g = √(β*D/(2:ℝ)^j)) (u : g ≤ B*((j:ℝ)+1)^2) :
    β * D ≤ B^2 * 2^j * ((j:ℝ)+1)^4 := by
  subst g
  have v := pow_le_pow_left₀ (Real.sqrt_nonneg _) u 2
  rw [Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity)] at v
  exact v.trans_eq (by ring)

end Fan

end Step

#print axioms Step.Fan.barrier
#print axioms Step.Fan.deficit

end YMCS.Torus.WilsonLoop.Time
