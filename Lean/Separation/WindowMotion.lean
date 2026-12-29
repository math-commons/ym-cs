import WindowConvex
/-! A linear modulus in the gap direction with costs only at the two endpoints. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}

variable [Fintype ι] {B : ℝ}

lemma from_ends (P M A : ι → ι → ℂ)
    (p : LinkRP.formPositive (fun i j => P i j - A i j))
    (m : LinkRP.formPositive (fun i j => M i j + A i j))
    (rp : LinkRP.formPositive P) (rm : LinkRP.formPositive M)
    (x : ∀ i, (P i i).re ≤ B) (y : ∀ i, (M i i).re ≤ B) (i j : ι) :
    ‖A i j‖ ≤ 2*B := by
  have t := polar_bound p i j
  have w := polar_bound m i j
  simp only [Complex.sub_re,Complex.add_re] at t w
  have u : ‖A i j‖ ≤ ‖P i j‖ + ‖P i j - A i j‖ :=
    (norm_sub_le (P i j) (P i j - A i j)).trans' (by rw [sub_sub_cancel])
  have v : ‖A i j‖ ≤ ‖M i j + A i j‖ + ‖M i j‖ :=
    (norm_sub_le (M i j + A i j) (M i j)).trans' (by rw [add_sub_cancel_left])
  linarith only [t,w,u,v,x i,x j,y i,y j,polar_bound rp i j,polar_bound rm i j]

theorem Hankel.motion (f : Hankel R K)
    (cost : ∀ t : ℤ, |t| ≤ R → ∀ i, (K t i i).re ≤ B)
    (d : 1 ≤ n) (u : (n:ℤ) * |h| ≤ R) (i j : ι) :
    (n:ℝ) * ‖K h i j - K 0 i j‖ ≤ 2*B := by
  have w : |(0:ℤ)| ≤ R := by
    rw [abs_zero]
    exact (show 0 ≤ (n:ℤ)*|h| by positivity).trans u
  have s (z : ι → ℂ) := two_sided (fun t => quad (K t) z)
    (fun _ _ x y => f.mid z x y) (f.positive w z) d u
  let D := fun a b => n • (K h a b - K 0 a b)
  have p : LinkRP.formPositive (fun a b => K (n*h) a b - D a b) := by
    intro z
    change 0 ≤ quad (fun a b => K (n*h) a b - n • (K h a b - K 0 a b)) z
    rw [quad_sub,quad_smul,quad_sub]
    exact (s z).1
  have m : LinkRP.formPositive (fun a b => K (-(n*h)) a b + D a b) := by
    intro z
    change 0 ≤ quad (fun a b => K (-(n*h)) a b + n • (K h a b - K 0 a b)) z
    rw [quad_add,quad_smul,quad_sub]
    exact (s z).2
  have a : |(n:ℤ)*h| ≤ R := by
    rwa [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℤ))]
  have b : |-((n:ℤ)*h)| ≤ R := by rwa [abs_neg]
  have t := from_ends _ _ D p m (f.positive a) (f.positive b) (cost _ a) (cost _ b) i j
  simpa only [D,nsmul_eq_mul,norm_mul,Complex.norm_natCast] using t

#print axioms from_ends
#print axioms Hankel.motion

end YMCS.Torus.WilsonLoop.Time.Separation

