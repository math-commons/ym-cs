import CrossLine

/-!
# Two copies, no subtraction constant

The real part of a product of differences of two line averages computes
the reflected comparison in lattice units. The two copies are independent
under the normalized signed density.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut


variable {α : Type} {H : Filter α} {w : α → Mesh 1} {L : Period}
variable {n m d : ℕ} {X : Samples n} {S : Finset (Fin n)}
variable {x : Marks w n} {ρ σ : ℝ} {k : ℤ} {j : Axis} {p : Label}
variable {v R : α → ℝ} {δ : ℝ} {q : ℕ}
variable {o : Mesh 1} {l : ℕ}

def lineY (o : Mesh 1) (p : Label) (s : Fin l → ℤ) (U : Field o.sides) :=
  (l:ℂ)⁻¹ * ∑ i, Y (beta 1 o.a) U (clockStep o.sides (s i)) p

def lineDifference (o : Mesh 1) (p : Label) (s : Fin l → ℤ) (U V : Field o.sides) :=
  lineY o p s U - lineY o p s V

def lineProduct (k : ℤ) (p : Label) (o : Mesh 1) (l : ℕ) :=
  (expectation (beta 1 o.a) k (fun U => expectation (beta 1 o.a) k (fun V =>
    lineDifference o p (evenTick l) U V * lineDifference o p (oddTick l) U V))).re

lemma line_cont (k : ℤ) (o : Mesh 1) (p : Label) (s : Fin l → ℤ) :
    Continuous (lineMean k o p s) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    ((Y_continuous ..).sub continuous_const).div_const _)

lemma line_null (k : ℤ) (o : Mesh 1) (p : Label) (s : Fin l → ℤ) :
    expectation (beta 1 o.a) k (lineMean k o p s) = 0 := by
  let F := fun i => localQ o.a (beta 1 o.a) k p (clockStep o.sides (s i))
  have c (i) : Continuous (F i) := ((Y_continuous ..).sub continuous_const).div_const _
  have n (i) : expectation (beta 1 o.a) k (F i) = 0 := by
    unfold F
    rw [← LeafTest.curvature_eq]
    exact mean_zero (beta_pos o).le k ((LeafTest.curvature ..).cont _)
  unfold lineMean
  rw [expect_factor,← sum_mean _ _ F c]
  simp only [n,sum_const_zero,mul_zero]

theorem line_difference (k : ℤ) (o : Mesh 1) (p : Label) (s : Fin l → ℤ) (U V : Field o.sides) :
    lineDifference o p s U V = (o.a:ℂ)^3 * (lineMean k o p s U - lineMean k o p s V) := by
  have a : (o.a:ℂ)^3 ≠ 0 := pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr o.pos.ne')
  rw [lineDifference,lineY,lineY,lineMean,lineMean,← mul_sub,← mul_sub,mul_left_comm,
    ← sum_sub_distrib,← sum_sub_distrib]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sub,localQ,localQ,mul_div_cancel₀ _ a,mul_div_cancel₀ _ a]
  ring

theorem line_product_eq (k : ℤ) (p : Label) (o : Mesh 1) (l : ℕ) :
    lineProduct k p o l = 2*o.a^6 * lineCross k p o l := by
  have b := centered_double (beta_pos o).le k (line_cont k o p (evenTick l))
    (line_cont k o p (oddTick l)) (line_null ..) (line_null ..)
  simp only [lineProduct,line_difference k,mul_mul_mul_comm ((o.a:ℂ)^3) _ ((o.a:ℂ)^3),
    expect_factor,b,lineCross,pairRead]
  rw [← pow_add,show (3:ℕ)+3 = 6 by decide,← Complex.ofReal_pow,Complex.re_ofReal_mul,
    Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat]
  ring

def lineScore (k : ℤ) (p : Label) (o : Mesh 1) :=
  lineProduct k p o (lineLength o)

theorem line_score_lower (k : ℤ) (z : ProbeLabel p) (b : PairBox q o)
    (a : o.a ≤ 1/(q:ℝ)/8) :
    2 * ‖centeredY k (fun _ => p) (pairAtPole o)‖ ≤ lineScore k p o := by
  obtain ⟨w,r⟩ := line_fits b a
  rw [lineScore,line_product_eq,centered_scale,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (pairAtPole o).grid.pos.le _),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (line_lower k z b w r) (by positivity : 0 ≤ 2*o.a^6)

/-- The test is needed only at a cofinal set of reciprocal time widths
for each convergent family of spatial counts. -/
def LineTest (k : ℤ) (H : Filter α) (v : α → ℝ) :=
  ∀ {w : α → Mesh 1}, AtSpacing v w → ∀ {L : Period} (h : L ∈ sizes),
    Tendsto w H (approach thermalNode L) →
    ∃ᶠ q : ℕ in atTop, ∀ r : 0 < 1/(q:ℝ),
      Tendsto (fun u => lineScore k (Cyclic.diag 0) (auxiliary h r (w u))) H (𝓝 0)

theorem collapse_of_line (b : LineTest k H v) : Collapse k H v := by
  rw [one_diagonal]
  intro w _ f L h t
  refine ((b f h t).and_eventually (band_widths h)).mono fun q y r => ?_
  have g := (spacing L).comp t
  have d := (y.1 r).div_const 2
  rw [zero_div] at d
  refine squeeze_zero_norm' ?_ d
  filter_upwards [eventually_box h r (y.2 r) t,
    g.eventually (gt_mem_nhds (by positivity : (0:ℝ) < 1/(q:ℝ)/8))] with u e z
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),mul_comm]
  have l := line_score_lower k (Or.inl rfl) e (le_of_lt z)
  rw [centered_diameter k _ h r f u] at l
  exact l

end YMCS.Marked.XJ.Match.Cross.Gram.Board
