import ParityMovingRealLimit
/-!
# Scaling and continuity of the normalized imaginary covariance coefficient
-/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory
open scoped Topology Classical
namespace YMCS.Curvature.Jet
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : ℝ → Ω → ℝ} {x y : Ω → ℝ}

variable (μ : Measure Ω) (a b h d e q : Ω → ℝ) (m n : ℝ)

def connectedFour :=
  (∫ X, h X * (a X * e X + d X * b X) + q X * (a X * b X) ∂μ) -
    (∫ X, q X ∂μ) * (∫ X, a X * b X ∂μ) -
    (m * (∫ X, h X * b X ∂μ) + (∫ X, h X * a X ∂μ) * n)

theorem connected_fields (p r : ℝ) :
    connectedFour μ (fun X => p*a X) (fun X => r*b X) h (fun X => p*d X)
      (fun X => r*e X) q (p*m) (r*n) =
      p*r * connectedFour μ a b h d e q m n := by
  have i (X : Ω) : h X * (p*a X * (r*e X) + p*d X * (r*b X)) +
      q X * (p*a X * (r*b X)) =
      (p*r) * (h X * (a X * e X + d X * b X) + q X * (a X * b X)) := by ring
  have j (X : Ω) : p*a X * (r*b X) = (p*r)*(a X*b X) := by ring
  have k (X : Ω) : h X * (r*b X) = r*(h X*b X) := by ring
  have l (X : Ω) : h X * (p*a X) = p*(h X*a X) := by ring
  simp only [connectedFour,i]
  simp only [j,k,l,integral_const_mul]
  ring

theorem connected_linear (t : ℝ) :
    connectedFour μ (fun X => t*a X) (fun X => t*b X) (fun X => t*h X) d e q m n =
      t^2 * connectedFour μ a b h d e q m n := by
  have i (X : Ω) : t*h X * (t*a X * e X + d X * (t*b X)) +
      q X * (t*a X * (t*b X)) =
      t^2 * (h X * (a X * e X + d X * b X) + q X * (a X * b X)) := by ring
  have j (X : Ω) : t*a X * (t*b X) = t^2*(a X*b X) := by ring
  have k (X : Ω) : t*h X * (t*b X) = t^2*(h X*b X) := by ring
  have l (X : Ω) : t*h X * (t*a X) = t^2*(h X*a X) := by ring
  simp only [connectedFour,i]
  simp only [j,k,l,integral_const_mul]
  ring

variable {μ a b h d e q m n} [IsFiniteMeasure μ]
    {A B H D E Q : ℝ → Ω → ℝ} {M N : ℝ → ℝ}

theorem connected_limit (p : BoundedRay μ A a) (r : BoundedRay μ B b)
    (s : BoundedRay μ H h) (u : BoundedRay μ D d) (v : BoundedRay μ E e)
    (w : BoundedRay μ Q q) (i : Tendsto M (𝓝 0) (𝓝 m)) (j : Tendsto N (𝓝 0) (𝓝 n)) :
    Tendsto (fun t => connectedFour μ (A t) (B t) (H t) (D t) (E t) (Q t) (M t) (N t))
      (𝓝 0) (𝓝 (connectedFour μ a b h d e q m n)) :=
  ((((s.mul ((p.mul v).add (u.mul r))).add (w.mul (p.mul r))).mean.sub
    (w.mean.mul (p.mul r).mean))).sub ((i.mul (s.mul r).mean).add ((s.mul p).mean.mul j))

#print axioms connected_fields
#print axioms connected_linear
#print axioms connected_limit
end YMCS.Curvature.Jet
end
