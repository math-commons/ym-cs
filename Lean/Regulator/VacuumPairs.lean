import SchurPrice
/-! The finite-order version of the farthest-pair argument. No sparse
disk or estimate away from the vacuum is needed. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation
open YMCS.Pointwise
variable {b r U V X : ℝ} {d : Prop}
variable {R G : ℝ}

open Real

def PairJets (d : Prop) (l : ℕ+) (τ : ℝ) :=
  ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧
    ∀ {m : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Inputs.Stage l τ m (fine l M) β C F → ∀ B : Branch l M β τ F,
    Solved τ M (β/l.val) (Schur.step l M τ C) B.output →
    ∀ e c, Jets d unit (entry B e c) (K * exp (-r * span c e))

lemma finite_across (hl : 2 ≤ l.val) (ht : 0 < τ) (h : PairJets d l τ)
    (y : ∀ {M : Shape} {f : Vars M → ℝ} {L : ℝ}, Jets d unit f L → ∀ t : ListOf M p,
      |iteratedFDeriv ℝ p f 0 (fun i => unit (t i))| ≤ L) :
    Across l τ (p+2) := by
  obtain ⟨r,K,hr,hk,a⟩ := h
  obtain ⟨d₀,pd₀,f⟩ := per_depth hl ht
  obtain ⟨Y,W,hy,hW,g⟩ := f 0
  let Z := W * (2 / ((Y/(((p+2:ℕ):ℝ)+1))/(((p+2:ℕ):ℝ)+1)))^(p+2)
  refine ⟨min d₀ r,max Z K,lt_min pd₀ hr,hk.trans (le_max_right _ _),?_⟩
  intro m M β C F s
  cases m with
  | zero =>
    have w := decay (by omega : 2 ≤ p+2) (Inputs.solved s) (by positivity) (g s (p+2))
    exact weaker (by unfold Z; positivity : 0 ≤ Z) (le_max_left _ _) (min_le_left _ _) w
  | succ m =>
    cases s with
    | step s B ok =>
      have hb := (Schur.history (tower_properties (data (Inputs.solved s)).2.1).1).1
      refine weaker hk (le_max_right _ _) (min_le_right _ _) ?_
      intro b
      obtain ⟨i,j,ne,dist⟩ := farthest (by omega) b
      obtain ⟨σ,hj,hi⟩ := order_pair i j ne
      have perm := (analytic ok).iteratedFDeriv_comp_perm (fun i => unit (b i)) σ
      let t := fun a : Fin p => b (σ a.castSucc.castSucc)
      have w := y (a s B ok (b j) (b i)) t
      rw [show span (b i) (b j) = diameter b from dist] at w
      rw [derivative,← perm]
      have eq := pair_exact B hb ok (b ∘ σ)
      simp only [derivative,Function.comp_apply,hj,hi] at eq
      refine (congrArg (fun x : ℝ => |x|) eq).le.trans ?_
      rw [Mixed.right ((pair_smooth B hb ok _ _).of_le (by simp))]
      simp only [spread_single,mem_univ,ite_true]
      exact w

theorem pair_three (hl : 2 ≤ l.val) (ht : 0 < τ) (h : PairJets d l τ) : Uniform l τ 3 := by
  apply cubic
  apply finite_across (p := 1) hl ht h
  intro M f L k t
  rw [← Real.norm_eq_abs,iteratedFDeriv_succ_apply_right]
  exact k.one (t 0)

theorem pair_four (hl : 2 ≤ l.val) (ht : 0 < τ) (h : PairJets True l τ) : Uniform l τ 4 := by
  apply quartic
  apply finite_across (p := 2) hl ht h
  intro M f L k t
  rw [← Real.norm_eq_abs,iteratedFDeriv_succ_apply_right,iteratedFDeriv_succ_apply_right]
  have s := k.two trivial (t 0) (t 1)
  rw [YMCS.Pointwise.second k.reg] at s
  exact s

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
