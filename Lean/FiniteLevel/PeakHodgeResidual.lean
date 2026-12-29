import PeakHodgeForward
/-!
# Only the covariant curl input is needed near the peak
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
variable {A₀ : (Axis → Uniform M) → Uniform M} {T₀ : α → (Axis → Uniform M) → Uniform M} {E : ℝ}
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)}
variable {k₀ : List (Tap Axis)} {paths : Axis → List (Tap Axis)}

def linearCost (b K : ℝ) := max (6*b+6) (2*transportCost b K+1)

lemma linearCost_pos (hb : 0 ≤ b) (K : ℝ) : 0 ≤ linearCost b K :=
  le_max_of_le_left (by positivity)

theorem Matched.linear_force (p : Matched P paths K) (f : LinkCap U h b)
    (hh : 0 < h) (hb : 0 ≤ b) (u : Cap U h) (small : h ≤ 1)
    (a : Force U h (liftKernel paths U (dual U h)) (radius h o) R t) (ht : t ≤ 1) :
    Residual (frozen P) (dual U h) o h R (linearCost b K) := by
  rintro (_|⟨i,j⟩) x hx
  · exact (norm_le_pi_norm (channel (dual U h)) x).trans ((f.channel_le hh hb u small).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.le))
  let Y := Shift.curl h (backwards (direct U)) (liftKernel paths U (dual U h)) i j
  let Z := flatCurl (P (dual U h)) i j
  have v : ‖h • Y x - Z x‖ ≤ 2*transportCost b K*h :=
    (norm_le_pi_norm _ x).trans (p.curl f hh hb (u.dual_le hh) i j)
  have d : ‖Y x‖ ≤ 1 := (a i j x hx).trans ht
  have y := norm_le_norm_sub_add (Z x) (h • Y x)
  rw [norm_sub_rev,norm_smul,Real.norm_eq_abs,abs_of_pos hh] at y
  have g : ‖Z x‖ ≤ (2*transportCost b K + 1)*h := by
    linarith only [y,v,mul_le_mul_of_nonneg_left d hh.le]
  exact g.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le)

#print axioms Matched.linear_force

end YMCS.Peak.Lattice
