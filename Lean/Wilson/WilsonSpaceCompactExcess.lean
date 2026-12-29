import WilsonSpaceCompactMoving
/-!
# The moving sharp pair stays within the projected disk asymptotically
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

def sharpExcess (r : Represents (shelf R) u.positive u.time φ) (m : RefinesSpace N)
    (w : Records N b k (sidesWithPoint L) (weightsWithPoint N) W)
    (z : Represents W g c ψ) (p q i : ℕ) (s t : Date) (y : Plane.Base (N i)) :=
  max 0 (dist (plate N b k L p q i (slotAt (span N) ((s.val+t.val)/2) i) y 0)
    (smoothPart u r m w z p q s t (chart _ y)) - missing u r w z p q s t)

lemma change_disk (x a b : ℂ) (s t : ℝ) :
    max 0 (dist x a - s) ≤ max 0 (dist x b - t) + dist a b + dist s t := by
  apply max_le
  · exact add_nonneg (add_nonneg (le_max_left _ _) dist_nonneg) dist_nonneg
  have q := dist_triangle_right x a b
  have h : t-s ≤ dist s t := by rw [dist_comm,Real.dist_eq]; exact le_abs_self _
  linarith only [h,q,le_max_right (0:ℝ) (dist x b - t)]

include u r m w z j e h

theorem moving_excess (p q : ℕ) :
    Tendsto (fun i => sharpExcess u r m w z p q i (S i) (T i) (v i)) atTop (𝓝 0) := by
  have f := continuous_subtype_val.continuousAt.tendsto.comp e
  have g := continuous_subtype_val.continuousAt.tendsto.comp h
  have l := (u.tests p).prices.round ((f.add g).div_const 2)
  have t := offset_excess u r m w z j p q a₀ c₀ l
  have d := (t.add (tendsto_iff_dist_tendsto_zero.mp (moving_center u r m w z j e h p q))).add
    (tendsto_iff_dist_tendsto_zero.mp (moving_radius u r w z e h p q))
  rw [zero_add,zero_add] at d
  exact squeeze_zero (fun i => le_max_left _ _) (fun i => change_disk _ _ _ _ _) d

#print axioms change_disk
#print axioms moving_excess
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
