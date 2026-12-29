import PeakBallCompare
/-!
# Volume estimates for a constant multiple of the working radius
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
variable {n : ℕ} {t q l : ℝ} {J : Uniform M →ₗ[ℝ] Uniform M} {W : Axis → Uniform M}
open YMCS.Torus.Prediction
variable {F : Axis → Uniform M} {χ ζ : Site M → ℝ} {p : ℝ} {v₀ : Uniform M}
variable {R L s a : ℝ} {ρ : Site M → ℝ} {C : ℝ → Uniform M → ℝ}
variable {A T : Finset (Site M)} {ω : List Axis}
variable {N k u : ℕ}
variable {o : Site M} {d₀ : ℝ}
variable {K G : ℝ} {w : Uniform M}
variable {α β : Type} [Fintype α] [Fintype β]
variable {z D₀ : ℝ} {u : Uniform M}

lemma local_volume (hh : 0 < h) (hr : h ≤ r) (a : h ≤ R) (d : R ≤ 125*r)
    (hb : 0 ≤ b) (f : ∀ x, radius h o x ≤ R → ‖w x‖ ≤ b) :
    localNorm h o R w ≤ 8000*r*√r*b := by
  have p := hh.trans_le hr
  have c : mass (radius h o) R w ≤ (zone (radius h o) R).card * b^2 := by
    unfold mass
    refine (sum_le_sum fun x hx => pow_le_pow_left₀ (norm_nonneg _)
      (f x (mem_filter.mp hx).2) 2).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]
    rfl
  apply (sq_le_sq₀ (local_nonneg hh _ _ _) (by positivity)).mp
  rw [physical_sq hh]
  have rp := hh.trans_le a
  have e : (3*R)^3 ≤ (375*r)^3 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith only [d]
  have u : (375*r)^3 ≤ (8000*r*√r)^2 := by
    rw [mul_pow (8000*r),Real.sq_sqrt p.le]
    linarith only [show 0 ≤ r^3 by positivity]
  rw [mul_pow (8000*r*√r)]
  refine (mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ h^3)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (((zone_card o hh a).trans e).trans u) (sq_nonneg _)

lemma whole_volume (hh : 0 < h) (hr : h ≤ r) (a : h ≤ R) (d : R ≤ 125*r)
    (hb : 0 ≤ b) (f : ∀ x, radius h o x ≤ R → ‖w x‖ ≤ b)
    (supp : ∀ x, R < radius h o x → w x = 0) :
    whole h w ≤ 8000*r*√r*b := by
  have e : inside (radius h o) R w = w := by
    funext x
    rw [inside_at]
    split
    · rfl
    · exact (supp _ (lt_of_not_ge ‹_›)).symm
  have z := local_volume hh hr a d hb f
  rwa [← whole_inside hh,e] at z

#print axioms local_volume
#print axioms whole_volume

end YMCS.Peak.Lattice
