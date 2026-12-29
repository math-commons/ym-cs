import WilsonSpaceTailMove
/-!
# Sharp covariance splits into a continuous orbital profile and a spatial defect
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Bridge Time

variable {N : ℕ → Shape} {b : ℕ → ℝ} {k : ℕ} {a : ℕ → ℕ}
    {t θ : ℝ} {x : ℕ → ℤ}

variable {L : ℕ → ℕ → ℕ} {F : ∀ i, ℕ → Plane.Base (N i) → ℂ}
    {p q : ℕ} {s : ℝ} {y : ℕ → ℤ}


variable {W : ℕ → ℕ → ℝ → ℂ}

variable {R : Responses} (u : TorusLimit N b k L θ R)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {φ : Point → E} (r : Represents (shelf R) u.positive u.time φ)

variable [CompleteSpace E]

variable (m : RefinesSpace N)

variable (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]
    {ψ : Point → D} {g : JointPositive W} {c : ∀ p q, ContinuousOn (W p q) (Set.Ioo 0 1)}
    (z : Represents W g c ψ)

variable {n : ℕ} {a₀ c₀ : Date}


def spread (r : Represents (shelf R) u.positive u.time φ) (m : RefinesSpace N)
    (x : E) (A : ℝ) (v : Area) : ℝ :=
  A - (⟪x,translation u r m (-v) x⟫_ℂ).re

include r m

lemma spread_cont (x : E) (A : ℝ) : Continuous (spread u r m x A) :=
  continuous_const.sub (Complex.continuous_re.comp
    (continuous_const.inner ((spatial_strong u r m x).comp continuous_neg)))

theorem spread_pair (f : Bump) (x : E) (A : ℝ) :
    f.cost (spread u r m x A) = f.mass * A -
      (⟪∫ y, f.window.val y • translation u r m (-y) x ∂areaLaw,x⟫_ℂ).re := by
  have l : Continuous (fun y => f.window.val y • translation u r m (-y) x) :=
    f.window.val.continuous.smul ((spatial_strong u r m _).comp continuous_neg)
  have a : Integrable (fun y => ⟪x,f.window.val y • translation u r m (-y) x⟫_ℂ) areaLaw :=
    (continuous_const.inner l).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← inner_conj_symm,Complex.conj_re,← integral_inner
    (l.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    Bump.mass,← integral_mul_const,
    show (∫ y, ⟪x,f.window.val y • translation u r m (-y) x⟫_ℂ ∂areaLaw).re =
      ∫ y, (⟪x,f.window.val y • translation u r m (-y) x⟫_ℂ).re ∂areaLaw from
        (integral_re a).symm,← integral_sub
          (show Integrable (fun y => f.fn y * A) areaLaw from
            (f.cont.mul continuous_const).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
          (show Integrable (fun y => (⟪x,f.window.val y • translation u r m (-y) x⟫_ℂ).re)
            areaLaw from a.re)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [spread,mul_sub,inner_smul_right,show f.window.val y = (f.fn y:ℂ) by rfl,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

include w z in
theorem spread_origin (p : ℕ) (t : Date) :
    spread u r m (retained u r w z p t) ((W (2*p) (2*p) t.val).re - 1) 0 =
      ‖residual u r w z p t‖^2 := by
  rw [spread,neg_zero,group_zero,← budget_split u r w z p t,← RCLike.re_to_complex,
    inner_self_eq_norm_sq,add_sub_cancel_left]

#print axioms spread_cont
#print axioms spread_pair
#print axioms spread_origin
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
