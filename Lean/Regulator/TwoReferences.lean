import UniformCount
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison Real
noncomputable section
variable {M N : Shape} {W : Laws N} {X Y : Laws M} {p : Budget}
    {S A a B F : ℝ} {ζ : ℂ} {e : Local Y B p.v p.L p.K}
variable {M₁ N₁ N' : Shape} {W₁ : Laws N₁} {X₁ Y₁ : Laws M₁} {W' : Laws N'}
    {p₁ : Budget} {e₁ : Local Y₁ B p₁.v p₁.L p₁.K} {ζ₁ : ℂ} {S₁ w b c : ℝ}
variable {I R : Shape} {X₀ Y₀ : Laws I} {X' Y' : Laws R} {β q : ℝ} {k : ℤ}

/-- The physical reference cube, a half cube, and the target.
The two comparisons use different parts of the identity fiber.
No thermal estimate or bound on a ratio of physical traces is assumed. -/
structure TwoRefs (p p₁ : Budget) (N N₁ N' : Shape) (β : ℝ) (k : ℤ)
    (X₀ Y₀ : Laws I) (X Y : Laws M) (X₁ Y₁ : Laws M₁) (X' Y' : Laws R)
    (F B w : ℝ) (e : Local Y B p.v p.L p.K) (e₁ : Local Y₁ B p₁.v p₁.L p₁.K)
    (S S₁ A a : ℝ) where
  large : p.large β
  other : p₁.large β
  before : Path p (Laws.start N β k) (Laws.start N β k) (Laws.start N β k) β X₀ Y₀ F
  after : Path p (Laws.start N β k) X₀ Y₀ F X Y B
  half : Path p₁ (Laws.start N₁ β k) (Laws.start N₁ β k) (Laws.start N₁ β k) β X₁ Y₁ B
  size : count M = 2*count M₁
  nn : 0 ≤ e.C
  main : Constants e S A a
  short : Constants e₁ S₁ A a
  target : Physical (Laws.start N' β k) X' Y'
  axes : Spectra (Laws.start N β k) (Laws.start N₁ β k) (Laws.start N' β k) w
  C : ℝ
  sign : 0 ≤ C
  price : 32*C ≤ A
  n : ℝ
  m : ℝ
  lengths : 1 ≤ n ∧ 1 ≤ m
  matched : PairedRead .loss w C Y' Y₀ n
  terminal : PairedRead .signed (1/2) C Y₁ Y m

variable (d : TwoRefs p p₁ N N₁ N' β k X₀ Y₀ X Y X₁ Y₁ X' Y' F B w e e₁ S S₁ A a)

include d in
theorem TwoRefs.stop (r : Alignment p e ζ S) (s : Alignment p₁ e₁ ζ₁ S₁)
    (m : Local Y' F (w*p.v) p.L (p.L*q)) (f : Test R) :
    0 < ‖Z N' β k‖ ∧
    Y'.mass / ‖Z N' β k‖ ≤ exp (absolutePrice p F B w q A) ∧
    f.variation Y' / ‖Z N' β k‖ ≤ exp (absolutePrice p F B w q A) *
      (f.product (Laws.start N' β k) X')^((1-theta m.K m.t F)/2) := by
  have j := (d.after.continue_grid (d.before.from_start d.large)).1
  have u := d.half.from_start d.other
  have t := d.axes.pressure j r u s d.size (d.terminal.thermal d.sign)
  have x := d.matched.cover t.1 d.sign
  have z := Reporting.mass
    ⟨d.large,d.before,d.after,r,d.target,t.1,t.2,x⟩ m f
  have cn := mul_nonneg (show (0:ℝ) ≤ 32 by norm_num) d.sign
  have v := exp_le_exp.mpr (uniform_price d.main d.short d.nn
    ((div_le_self cn d.lengths.2).trans d.price)
    ((div_le_self cn d.lengths.1).trans d.price) t.1 F q)
  have y := d.target.run.pairs (Laws.initial _ _ _)
  have z' := Laws.actual_positive N' β k
  refine ⟨z.1,z.2.1.trans v,z.2.2.trans (mul_le_mul_of_nonneg_right v
    (rpow_nonneg ?_ _))⟩
  exact (sq_nonneg _).trans ((Test.cauchy z' y.1 f).trans (Test.monotone z' y.2 y.1 f))

end
end YMCS.Torus.Vacuum.Forest
