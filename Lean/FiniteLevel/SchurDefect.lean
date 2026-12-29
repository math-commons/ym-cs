import SchurGaugeCost
/-!
# Testing a local quadratic error against the same coarse Gaussian at each step
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Torus hiding face
open ProbabilityTheory MeasureTheory
variable {L : ℕ+} {β : ℝ}
variable {τ : ℝ} {C : Schur.Cov (cube L)}
namespace Frame
variable (s : Frame τ (cube L) β C)
local instance measure {N : Shape} {b : ℝ} {d : Schur.Cov N} (u : Frame τ N b d) :
    MeasurableSpace u.space := borel _
local instance isBorel {N : Shape} {b : ℝ} {d : Schur.Cov N} (u : Frame τ N b d) :
    BorelSpace u.space := ⟨rfl⟩

def Good {N : Shape} {b : ℝ} {d : Schur.Cov N} (u : Frame τ N b d)
    (F : Fields N → ℂ) :=
  Continuous F ∧ Integrable (fun z => F (u.map z)) (stdGaussian u.space)

def Error (L : ℕ+) (β τ : ℝ) (F : Config L → ℂ) (budget : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (i j : ι → Wire L) (c : ℂ),
    GradientInvariant (quad a i j) ∧
    (∀ x, F x = c + (β:ℂ) * quad a i j x) ∧
    ‖c‖ + allowance τ * ∑ k, ‖a k‖ ≤ budget

variable {F G : Config L → ℂ} {budget : ℝ}

theorem compare (ht : 0 < τ) (g : s.Good G)
    (e : Error L β τ (fun x => F x - G x) budget) :
    ‖s.avg F - s.avg G‖ ≤ budget := by
  obtain ⟨ι,v,a,i,j,c,p,w,b⟩ := e
  have q := gauge_integrable a i j p s.map
  have h : (fun z => F (s.map z)) =
      fun z => c + (β:ℂ) * quad a i j (s.map z) + G (s.map z) := by
    funext z
    exact sub_eq_iff_eq_add.mp (w _)
  have u : Integrable (fun z => c + (β:ℂ) * quad a i j (s.map z)) (stdGaussian s.space) :=
    (integrable_const c).add (q.const_mul _)
  rw [avg,avg,h,integral_add u g.2,
    add_sub_cancel_right, integral_add (integrable_const _) (q.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  refine (norm_add_le _ _).trans (le_trans (add_le_add (le_refl _) ?_) b)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Schur.history (s.orbit.history ht)).1]
  exact s.cost ht a i j p

end Frame

#print axioms Frame.Good
#print axioms Frame.Error
#print axioms Frame.compare

end YMCS.Curvature.Block
