import SchurPrimitive
/-!
# A bounded row for the field including winding, up to a periodic real gradient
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
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {C : Schur.Cov (cube L)} {τ : ℝ} {J : E →L[ℝ] Config L}

def GradientInvariant (f : Config L → ℂ) : Prop :=
  ∀ x y, (∀ c, ∃ t : Point L → ℝ, ∀ p i, (x-y) c p i = gradientAt t p i) → f x = f y

omit [FiniteDimensional ℝ E] in
theorem gradient_rep {f : Config L → ℂ} (p : GradientInvariant f) (J : E →L[ℝ] Config L) :
    (fun z => f (J z)) = fun z => f (gaugeMap J z) := by
  funext z
  symm
  apply p
  intro c
  apply primitive _ (gauge_flat J z c)
  intro i
  have h := gauge_mean J z c i
  rw [mean] at h
  exact (div_eq_zero_iff.mp h).resolve_right (by positivity)

def meanTest (L : ℕ+) (c i : Axis) : Config L →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => mean (M:=cube L) A c i
    map_add' := fun a b => mean_add a b c i
    map_smul' := fun r a => mean_smul r a c i }

def harmonicRow (J : E →L[ℝ] Config L) (c i : Axis) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((meanTest L c i).comp J)

lemma harmonic_eq (J : E →L[ℝ] Config L) (c i : Axis) (z : E) :
    mean (M:=cube L) (J z) c i = ⟪harmonicRow J c i,z⟫ := by
  rw [harmonicRow,InnerProductSpace.toDual_symm_apply]
  rfl

def gaugeRow (J : E →L[ℝ] Config L) (i : Wire L) := row J i + harmonicRow J i.1 i.2.2

theorem row_gauge (J : E →L[ℝ] Config L) (i : Wire L) (z : E) :
    gaugeMap J z i.1 i.2.1 i.2.2 = ⟪gaugeRow J i,z⟫ := by
  rw [gauge_eq,gaugeRow,inner_add_left,← harmonic_eq,← tailField_eq]

theorem harmonic_bound (ht : 0 < τ) (a : Balanced (M:=cube L) τ β J) (c i : Axis) :
    β * ‖harmonicRow J c i‖^2 ≤ 2 * τ := by
  have g := a (harmonicRow J c i) c i
  rw [harmonic_eq,real_inner_self_eq_norm_sq] at g
  by_cases h : ‖harmonicRow J c i‖ = 0
  · rw [h,sq,mul_zero,mul_zero]
    positivity
  rw [sq (‖harmonicRow J c i‖^2),← mul_assoc] at g
  exact le_of_mul_le_mul_right g (sq_pos_of_ne_zero h)

#print axioms gradient_rep
#print axioms harmonic_eq
#print axioms row_gauge
#print axioms harmonic_bound

end YMCS.Curvature.Block
