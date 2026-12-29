import MassInputs
import DeckSiteRate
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

open Forest.Coupling
variable {m : ℕ+} {B γ A : ℝ}

lemma positive_heat (pr : Forest.Prices p.c₀ D) (a : 0 < γ)
    (s : RateRange p m γ) {f : Family p m}
    (c : ∀ B h n, Centers (f B h n) A) :
    ∃ K, ∀ᶠ B : ℝ in atTop, ∀ n,
      positiveCost l k m B n ≤ K + 15/2 * log B := by
  have t : Tendsto (fun B : ℝ => count (doubled m) * exp (-(24*γ*B))) atTop (𝓝 0) := by
    have u : Tendsto (fun B : ℝ => 24*γ*B) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp u).const_mul (count (doubled m))
  refine ⟨A + 2*log 2 + Forest.slope p.C 0 D * count (doubled m),?_⟩
  filter_upwards [s.1,eventually_ge_atTop p.B,t.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with B h v q n
  exact pair_cost (f B v n) pr (p.large.trans v) (h n) q.le (c B v n)

def ReadyMass (p : Setup l τ k) (m : ℕ+) (D C E K : ℝ) :=
  Forest.Prices p.c₀ D ∧
    ∀ᶠ B : ℝ in atTop, ∀ n,
      (∃ x, Anchor p (doubled m) B n C x) ∧
      (∃ y, Anchor p (halved m) B n E y) ∧
      positiveCost l k m B n ≤ K + 15/2 * log B

lemma choose_cube (j : ℕ) (b : 1 ≤ j) :
    ∃ m : ℕ+, j ≤ m.val ∧
      Forest.Fold.roomier (doubled m) j ∧ count (doubled m) ≤ 1728 * (j:ℝ)^3 ∧
      Forest.Fold.roomier (halved m) j ∧ count (halved m) ≤ 1728 * (j:ℝ)^3 := by
  let m : ℕ+ := ⟨4*j+2,by omega⟩
  have d : (m.val:ℝ) ≤ 6*j := by exact_mod_cast (show m.val ≤ 6*j by unfold m; simp; omega)
  have h : count (doubled m) ≤ 1728 * (j:ℝ)^3 := by
    rw [ratio_double,half_volume]
    linarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) d 3]
  have r : Forest.Fold.roomier (halved m) j := by
    intro i
    simp only [halved]
    split
    · exact le_rfl
    · change m.val ≤ 2*m.val; omega
  refine ⟨m,by unfold m; simp; omega,?_,h,r,?_⟩
  · intro i
    change m.val ≤ 2*m.val
    omega
  rw [ratio_double] at h
  linarith only [h,Forest.count_pos (halved m)]

theorem ByMatrices.ready_mass (h : ByMatrices l τ k) (hl : 32 ≤ l.val) :
    ∃ (p : Setup l τ k) (m : ℕ+) (D C E K : ℝ), ReadyMass p m D C E K := by
  obtain ⟨p,_,_,_,_,_,_,g⟩ := h
  let r : ℕ+ := ⟨p.m+58,by omega⟩
  have v := ((g r (by unfold r; simp) (by unfold r; simp)).2
    (by unfold r; simp) (cells _ _ _)).2 1728
  obtain ⟨j,hj,t,a,b⟩ := (v.and ((ready_shape 1728 p.C₃ p.T p.r p.t p.s₂.disk.data.pos).and
    ((eventually_ge_atTop p.m).and (eventually_ge_atTop 58)))).exists
  obtain ⟨m,u,w,e,w',e'⟩ := choose_cube j (by omega)
  obtain ⟨⟨f,c⟩,r₁⟩ := g m (a.trans u) (by omega)
  obtain ⟨γ,q,s⟩ := (r₁ (by omega) (cells _ _ _)).1
  obtain ⟨D,pr⟩ := Forest.prices p.low
  obtain ⟨C,r₂⟩ := (hj _ w e).anchor (by omega) (t _ w e).1
  obtain ⟨E,r₃⟩ := (hj _ w' e').anchor (by omega) (t _ w' e').1
  obtain ⟨K,r₄⟩ := positive_heat pr q s (f := f) (fun B h n => (c B h n).2.2.2)
  refine ⟨p,m,D,C,E,K,pr,?_⟩
  filter_upwards [r₂,r₃,r₄] with B x y z n using ⟨x n,y n,z n⟩

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
