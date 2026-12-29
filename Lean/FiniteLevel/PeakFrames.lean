import PeakNormalize
/-!
# A short change of frame turns each link into a local average with quadratic error
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Peak

variable {ι R : Type} [Fintype ι] [NormedDivisionRing R] [NormedAlgebra ℝ R]
  {h s d : ℝ} {U A B V : R}


variable (p : Law ι) {X Y Z : ι → R}

theorem covariance (a : ∀ i, ‖X i - 1‖ ≤ s) (b : ∀ i, ‖Z i - 1‖ ≤ h) :
    ‖p.avg (fun i => X i * Z i) - p.avg X * p.avg Z‖ ≤ 2*s*h := by
  have e : p.avg (fun i => (X i - 1) * (Z i - 1)) - (p.avg X-1)*(p.avg Z-1) =
      p.avg (fun i => X i * Z i) - p.avg X * p.avg Z := by
    simp only [mul_sub,sub_mul,mul_one,one_mul,p.sub,p.constant]
    abel
  have f : 0 ≤ s := (norm_nonneg _).trans (p.near a)
  rw [← e]
  apply (norm_sub_le _ _).trans
  have r := p.norm_avg (fun i => (X i - 1)*(Z i - 1)) (h:=s*h)
    (fun i => by rw [norm_mul]; exact mul_le_mul (a i) (b i) (norm_nonneg _) f)
  rw [norm_mul]
  linarith only [r,mul_le_mul (p.near a) (p.near b) (norm_nonneg _) f]

theorem transfer (a : ∀ i, ‖X i - 1‖ ≤ s) (b : ∀ i, ‖Z i - 1‖ ≤ h)
    (c : ∀ i, ‖U*Y i - X i*Z i‖ ≤ d) :
    ‖U*p.avg Y - p.avg X * p.avg Z‖ ≤ d+2*s*h := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (p.avg (fun i => X i*Z i)) _).trans
  apply add_le_add _ (covariance p a b)
  rw [← p.left,← p.sub]
  exact p.norm_avg _ c

theorem frames (u : ‖U‖ = 1) (x : ∀ i, ‖X i‖ = 1) (z : ∀ i, ‖Z i‖ = 1)
    (a : ∀ i, ‖X i - 1‖ ≤ s) (b : ∀ i, ‖Y i - 1‖ ≤ s)
    (v : ∀ i, ‖Z i - 1‖ ≤ h) (f : s ≤ 1/2)
    (c : ∀ i, ‖U*Y i - X i*Z i‖ ≤ d) :
    ‖(unit (p.avg X))⁻¹ * (U * unit (p.avg Y)) - p.avg Z‖ ≤
      4*(d+2*s*h) + 2*h^2 := by
  have e := transfer p a v c
  have i := (near_unit (p.near a) f).1
  have j := (near_unit (p.near b) f).1
  obtain ⟨r,w⟩ := p.band Z z v
  have h := scale u (p.norm_avg X (fun i => (x i).le)) r w e
  exact unit_bound (by linarith only [i]) j w e h

#print axioms covariance
#print axioms transfer
#print axioms frames

end YMCS.Peak
