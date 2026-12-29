import TorusAbsolute
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}

variable {x y w n a L C : ℝ}

/-- Decompose a whole-box scalar into the common local answer per
site and a summable remainder. Distances are in units in which the
first excluded patch has size n. Errors in the local answer can also
be included as residual terms at distance n. -/
structure PatchMoment (x a n L C : ℝ) where
  I : Type
  coeff : I → ℝ
  dist : I → ℝ
  tail : ∀ i, coeff i ≠ 0 → n ≤ dist i
  total : HasSum coeff (x-a*L)
  price : ∃ r, HasSum (fun i => |coeff i| * (dist i)^4) r ∧ r ≤ a*C

theorem PatchMoment.cost (p : PatchMoment x a n L C) (h : 0 < n) :
    n^4 * |x-a*L| ≤ a*C := by
  obtain ⟨r,t,b⟩ := p.price
  have g (i) : |n^4*p.coeff i| ≤ |p.coeff i| * (p.dist i)^4 := by
    by_cases v : p.coeff i = 0
    · simp [v]
    rw [abs_mul,abs_of_pos (by positivity : 0 < n^4),mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le (p.tail i v) 4) (abs_nonneg _)
  rw [← abs_of_pos (show 0 < n^4 by positivity),← abs_mul]
  apply le_trans _ b
  rw [abs_le]
  exact ⟨neg_le.mp (hasSum_le (fun i => (neg_le_abs _).trans (g i))
    (p.total.mul_left _).neg t),hasSum_le (fun i => (le_abs_self _).trans (g i))
    (p.total.mul_left _) t⟩

/-- The right-hand reference box has at most eight times the cube
of the comparison length. The ratio w may be less than one. -/
structure PairedPatch (x y w n C : ℝ) where
  density : ℝ
  sites : ℝ
  volume : sites ≤ 8*n^3
  left : PatchMoment x (w*sites) n density C
  right : PatchMoment y sites n density C

theorem PairedPatch.delta (d : PairedPatch x y w n C) (h : 0 < n)
    (g : 0 ≤ w) (c : 0 ≤ C) :
    n * |x-w*y| ≤ w*(16*C) := by
  have v := d.left.cost h
  have u := mul_le_mul_of_nonneg_left (d.right.cost h) g
  have k := mul_le_mul_of_nonneg_right d.volume (mul_nonneg g c)
  apply (mul_le_mul_iff_right₀ (show 0 < n^3 by positivity)).mp
  have z : |x-w*y| ≤ |x-w*d.sites*d.density|+w*|y-d.sites*d.density| := by
    have m := abs_sub_le x (w*d.sites*d.density) (w*y)
    rw [abs_sub_comm (w*d.sites*d.density),mul_assoc w d.sites,← mul_sub,abs_mul,
      abs_of_nonneg g] at m
    simpa only [mul_assoc] using m
  linarith only [v,u,k,mul_le_mul_of_nonneg_left z (show 0 ≤ n^4 by positivity)]

end
end YMCS.Torus.Vacuum.Forest
