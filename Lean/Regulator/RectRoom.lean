import RectRates
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

open Forest.Fold (roomier amplitude surcharge)
variable {μ C t r : ℝ}

lemma site_charge (P C r t : ℝ) (h : 0 < μ) :
    ∀ᶠ R : ℕ in atTop, ∀ V : ℝ, 0 < V → ∀ M : Shape, count M ≤ V*P*(R:ℝ)^3 →
      surcharge C r t μ M R ≤ V := by
  let G := amplitude C r t
  have a := (summable_pow_mul_exp_neg_nat_mul 3 h).tendsto_atTop_zero
  have k := (a.mul_const (P * |G| * r^2)).eventually
    (gt_mem_nhds (show 0*(P*|G| * r^2) < 1 by norm_num))
  filter_upwards [k] with R z V v M u
  change count M * (exp (-(μ*R))*G*r^2) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self G) (exp_pos _).le)
    (sq_nonneg r)) (Forest.count_pos M).le).trans ?_
  refine (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤
    exp (-(μ*R))*|G| * r^2)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_of_le_one_right v.le z.le)
  rw [neg_mul]
  ring

lemma full_room (p : Setup l τ k) (ha : 0 < a) :
    ∀ᶠ F : ℝ in atTop, ∀ V : ℝ, 0 < V → ∀ M, WindowSize a V F M →
      Tall p.m M ∧ Periods p.C₃ p.r p.t p.s₂.r V M := by
  let P : ℝ := (16/a)^3
  have t : Tendsto (fun F : ℝ => ⌊a*F/8⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_id.const_mul_atTop ha).atTop_div_const
      (by norm_num : (0:ℝ)<8))
  have hμ := p.s₂.disk.data.pos
  filter_upwards [t.eventually (site_charge P p.C₃ p.r (p.t/2) hμ),
    t.eventually (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (3/p.s₂.r))),
    t.eventually (eventually_ge_atTop p.m),eventually_ge_atTop (0:ℝ)] with F g n y e
  intro V hv M s
  let j := ⌊a*F/8⌋₊
  have u : (j:ℝ) ≤ a*F/8 := Nat.floor_le (by positivity)
  have v : a*F/8 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have m : p.m ≤ j := y
  have b : (2:ℝ) ≤ j := by exact_mod_cast p.wide.trans m
  have h : Forest.Fold.roomier M j := by
    intro i
    have w : 4*(j:ℝ)+2 ≤ (M i).val := by linarith only [u,b,s.1 i]
    exact_mod_cast w
  refine ⟨fun i => by have := h i; omega,j,h,(div_le_iff₀' hμ).mp n,g V hv M (s.2.trans ?_)⟩
  have d : F ≤ 16/a*j := by rw [div_mul_eq_mul_div,le_div_iff₀ ha]; nlinarith only [b,v]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e d 3) hv.le).trans_eq
    (by change V*(16/a*j)^3 = V*P*(j:ℝ)^3; rw [mul_pow,← mul_assoc])



end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
