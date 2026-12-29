import WilsonSpaceCompactUniform
/-!
# The center and error radius vary continuously with both dates and the spatial offset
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

variable {v : ∀ i, Plane.Base (N i)} {a₁ : Area}
    (j : Tendsto (fun i => chart _ (v i)) atTop (𝓝 a₁))
variable {S T : ℕ → Date} (e : Tendsto S atTop (𝓝 a₀)) (h : Tendsto T atTop (𝓝 c₀))

include u r w z

theorem retained_cont (p : ℕ) : Continuous (retained u r w z p) :=
  (project u r w z).continuous.comp
    (continuousOn_iff_continuous_restrict.mp (z.packet_cont (2*p)))

theorem residual_cont (p : ℕ) : Continuous (residual u r w z p) :=
  (remainder u r w z).continuous.comp
    (continuousOn_iff_continuous_restrict.mp (z.packet_cont (2*p)))

include e h

theorem moving_radius (p q : ℕ) :
    Tendsto (fun i => missing u r w z p q (S i) (T i)) atTop
      (𝓝 (missing u r w z p q a₀ c₀)) :=
  ((residual_cont u r w z q).continuousAt.tendsto.comp e).norm.mul
    ((residual_cont u r w z p).continuousAt.tendsto.comp h).norm

include m j

theorem moving_center (p q : ℕ) :
    Tendsto (fun i => smoothPart u r m w z p q (S i) (T i) (chart _ (v i))) atTop
      (𝓝 (smoothPart u r m w z p q a₀ c₀ a₁)) := by
  have d := (retained_cont u r w z p).continuousAt.tendsto.comp h
  have a := (spatial_strong u r m (retained u r w z p c₀)).continuousAt.tendsto.comp j.neg
  have b : Tendsto (fun i => translation u r m (-(chart _ (v i))) (retained u r w z p (T i)))
      atTop (𝓝 (translation u r m (-a₁) (retained u r w z p c₀))) := by
    refine a.congr_dist ?_
    have b₀ (v : Area) (a b : E) : dist (translation u r m v a) (translation u r m v b) = dist a b :=
      (translation u r m v).isometry.dist_eq _ _
    simp only [Function.comp_apply,b₀]
    simpa only [dist_self,Function.comp_apply] using (tendsto_const_nhds (x:=retained u r w z p c₀)).dist d
  exact ((retained_cont u r w z q).continuousAt.tendsto.comp e).inner b

#print axioms retained_cont
#print axioms residual_cont
#print axioms moving_radius
#print axioms moving_center
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
