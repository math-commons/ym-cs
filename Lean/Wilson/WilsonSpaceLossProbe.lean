import WilsonSpaceLossTest
/-!
# Smeared covariance is bounded by the squared projected norm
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


include r

theorem response_limit (p : ℕ) (t : Date) (h : Near (span N) atTop x t.val)
    (f : Bump) :
    Tendsto (fun i => (f.response (anchorField N b k L p x i)).re) atTop
      (𝓝 (‖probes u r (p,f.window,t)‖ ^ 2)) := by
  have a := (u.limit p p f.window f.window _ t.2 _ h).sub_const 1
  have j : Tendsto (fun i => f.response (anchorField N b k L p x i)) atTop
      (𝓝 (R p p f.window f.window t.val - 1)) := by
    refine a.congr (fun i => ?_)
    rw [tested,add_sub_cancel_left,Bump.response,stencil,stencil]
    simp_rw [anchor_plane]
  have l := probe_inner u r p p f.window f.window t t
  rw [show (t.val+t.val)/2=t.val by ring] at l
  rw [← l] at j
  rw [← inner_self_eq_norm_sq (𝕜:=ℂ),RCLike.re_to_complex]
  exact Complex.continuous_re.continuousAt.tendsto.comp j

include m w z

theorem retained_bound (p : ℕ) (t : Date) (f : Bump) :
    ‖probes u r (p,f.window,t)‖ ≤ f.mass * ‖retained u r w z p t‖ := by
  rw [point_identity u r m w z,Bump.mass,← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [norm_smul,LinearIsometryEquiv.norm_map,show f.window.val y = (f.fn y:ℂ) by rfl,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (f.nonneg _)]

#print axioms response_limit
#print axioms retained_bound
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
