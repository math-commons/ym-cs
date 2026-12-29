import LoopTimeSlope
/-!
# A dimension-free linear modulus for a common shift of one part of the product
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

variable {ι : Type} [Fintype ι]

lemma polar_bound {F : ι → ι → ℂ} (p : LinkRP.formPositive F) (i j : ι) :
    2 * ‖F i j‖ ≤ (F i i).re + (F j j).re := by
  have x := (Complex.nonneg_iff.mp (LinkRP.diag_pos p i)).1
  have y := (Complex.nonneg_iff.mp (LinkRP.diag_pos p j)).1
  apply le_of_sq_le_sq _ (add_nonneg x y)
  nlinarith only [sq_nonneg ((F i i).re - (F j j).re),LinkRP.schwarz p i j]

lemma matrix_shift (P M A : ι → ι → ℂ)
    (p : LinkRP.formPositive (fun i j => P i j - A i j))
    (m : LinkRP.formPositive (fun i j => M i j + A i j))
    (x : ∀ i j, ‖P i j‖ ≤ 1) (y : ∀ i j, ‖M i j‖ ≤ 1) (i j : ι) :
    ‖A i j‖ ≤ 2 := by
  have h := polar_bound p i j
  have g := polar_bound m i j
  simp only [Complex.sub_re,Complex.add_re] at h g
  have u : ‖A i j‖ ≤ ‖P i j‖ + ‖P i j - A i j‖ :=
    (norm_sub_le (P i j) (P i j - A i j)).trans' (by rw [sub_sub_cancel])
  have v : ‖A i j‖ ≤ ‖M i j + A i j‖ + ‖M i j‖ :=
    (norm_sub_le (M i j + A i j) (M i j)).trans' (by rw [add_sub_cancel_left])
  linarith only [h,g,u,v,x i j,y i j,(Complex.re_le_norm _).trans (x i i),
    (Complex.re_le_norm _).trans (x j j),(Complex.re_le_norm _).trans (y i i),
    (Complex.re_le_norm _).trans (y j j)]

lemma quad_smul (n : ℕ) (A : ι → ι → ℂ) (z : ι → ℂ) :
    quad (fun i j => n • A i j) z = n • quad A z := by
  simp only [quad,smul_sum,mul_smul_comm]

lemma quad_add (A B : ι → ι → ℂ) (z : ι → ℂ) :
    quad (fun i j => A i j + B i j) z = quad A z + quad B z := by
  simp only [quad,mul_add,sum_add_distrib]

lemma quad_sub (A B : ι → ι → ℂ) (z : ι → ℂ) :
    quad (fun i j => A i j - B i j) z = quad A z - quad B z := by
  simp only [quad,mul_sub,sum_sub_distrib]

variable {β : ℝ} (l : ℕ) (C : ℕ → Spatial N) {R h : ℤ} {n : ℕ}

theorem cross_lipschitz (a : EvenBox N) (b : 1 ≤ β)
    (W : ι → Tape ℤ) (q : ∀ i, Room N (W i) R)
    (d : 1 ≤ n) (u : (n:ℤ) * |h| ≤ R) (i j : ι) :
    (n:ℝ) * ‖cross β l C W h i j - cross β l C W 0 i j‖ ≤ 2 := by
  let K := cross β l C W
  have v (t x y) : ‖K t x y‖ ≤ 1 := pair_le _ _ _ a _ _
  have w : |(0:ℤ)| ≤ R := by
    rw [abs_zero]
    exact (show 0 ≤ (n:ℤ)*|h| by positivity).trans u
  have s (z : ι → ℂ) := two_sided (fun t => quad (K t) z)
    (fun _ _ x y => cross_mid l C W a b q z x y)
    (cross_positive l C W a b q w z) d u
  let D := fun i j => n • (K h i j - K 0 i j)
  have p : LinkRP.formPositive (fun i j => K (n*h) i j - D i j) := by
    intro z
    change 0 ≤ quad (fun i j => K (n*h) i j - n • (K h i j - K 0 i j)) z
    rw [quad_sub,quad_smul,quad_sub]
    exact (s z).1
  have m : LinkRP.formPositive (fun i j => K (-(n*h)) i j + D i j) := by
    intro z
    change 0 ≤ quad (fun i j => K (-(n*h)) i j + n • (K h i j - K 0 i j)) z
    rw [quad_add,quad_smul,quad_sub]
    exact (s z).2
  have t := matrix_shift _ _ D p m (v _) (v _) i j
  simpa only [D,K,nsmul_eq_mul,norm_mul,Complex.norm_natCast] using t

theorem jitter (a : EvenBox N) (b : 1 ≤ β) {x y : Tape ℤ}
    (p : Room N x R) (q : Room N y R) (d : 1 ≤ n) (u : (n:ℤ) * |h| ≤ R) :
    (n:ℝ) * ‖pair β l C x (move h y) - pair β l C x y‖ ≤ 2 := by
  have v (i : Fin 2) : Room N (![x,y] i) R := by
    fin_cases i
    · exact p
    exact q
  have t := cross_lipschitz l C a b ![x,y] v d u 1 0
  simp only [cross,move_zero] at t
  exact t

#print axioms polar_bound
#print axioms matrix_shift
#print axioms quad_smul
#print axioms quad_add
#print axioms quad_sub
#print axioms cross_lipschitz
#print axioms jitter

end YMCS.Torus.WilsonLoop.Time
