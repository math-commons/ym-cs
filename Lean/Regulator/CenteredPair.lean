import PairVacuum
/-! It suffices to bound the change of a single Hessian entry away from zero.
No growth in the constant term is allowed or needed. -/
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

def move (e c : AngleSlot M) (b : ListOf M p) (x : Fin p → ℝ) :=
  entry B e c (spreadMap b univ x) - entry B e c 0

def Change (p : ℕ) (ρ δ K : ℝ) : Prop :=
  ∀ (e c : AngleSlot M) (b : ListOf M p),
    Extension ρ (K * Real.exp (-δ * span c e)) (move B e c b)

def ChangeTest (l : ℕ+) (τ : ℝ) (p : ℕ) : Prop :=
  ∃ ρ δ K : ℝ, 0 < ρ ∧ 0 < δ ∧ 0 ≤ K ∧
    ∀ {m : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {F : Field (fine l M) → ℝ},
    Inputs.Stage l τ m (fine l M) β C F → ∀ B : Branch l M β τ F,
    Solved τ M (β/l.val) (Schur.step l M τ C) B.output → Change B p ρ δ K

lemma remove_base (h : PairResponse B p ρ δ K) (hr : 0 < ρ) :
    Change B p ρ δ (2*K) := by
  intro e c b
  obtain ⟨H,a,bnd,g⟩ := h e c b
  refine ⟨fun z => H z - H 0,fun z hz => (a z hz).sub analyticAt_const,?_,?_⟩
  · intro z hz
    refine (norm_sub_le _ _).trans ((add_le_add (bnd _ hz) (bnd _ (mem_ball_self hr))).trans_eq ?_)
    ring
  have z := g.self_of_nhds
  simp only [Function.comp_apply,Complex.ofRealCLM_apply,map_zero] at z
  filter_upwards [g] with x hx
  simp only [move,Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_sub,z] at hx ⊢
  rw [hx]

lemma add_base {d L : ℝ} (hk : 0 ≤ K) (hL : 0 ≤ L)
    (s : Change B p ρ δ K)
    (u : ∀ e c : AngleSlot M, |entry B e c 0| ≤ L * Real.exp (-d * span c e)) :
    PairResponse B p ρ (min δ d) (K+L) := by
  intro e c b
  obtain ⟨H,a,bd,g⟩ := s e c b
  refine ⟨fun z => H z + (entry B e c 0:ℂ),fun z hz => (a z hz).add analyticAt_const,?_,?_⟩
  · intro z hz
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,add_mul]
    have q {r t : ℝ} (h : r ≤ t) :
        Real.exp (-t * span c e) ≤ Real.exp (-r * span c e) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (Nat.cast_nonneg _))
    exact add_le_add ((bd _ hz).trans (mul_le_mul_of_nonneg_left (q (min_le_left _ _)) hk))
      ((u e c).trans (mul_le_mul_of_nonneg_left (q (min_le_right _ _)) hL))
  filter_upwards [g] with x hx
  simp only [move,Function.comp_apply,Complex.ofRealCLM_apply,Complex.ofReal_sub] at hx ⊢
  exact sub_eq_iff_eq_add.mp hx

theorem test_iff (ht : 0 < τ) : ChangeTest l τ p ↔ PairTest l τ p := by
  constructor
  · rintro ⟨ρ,δ,K,hr,hd,hk,s⟩
    obtain ⟨d,L,pd,pl,k⟩ := uniform_zero ht
    refine ⟨ρ,_,_,hr,lt_min hd pd,add_nonneg hk pl.le,?_⟩
    intro m M β C F h B ok
    have hb := (Schur.history (tower_properties (data (Inputs.solved h)).2.1).1).1
    exact add_base B hk pl.le (s h B ok) (k hb B ok)
  · rintro ⟨ρ,δ,K,hr,hd,hk,s⟩
    exact ⟨ρ,δ,2*K,hr,hd,by positivity,fun h B ok => remove_base B (s h B ok) hr⟩

theorem change_jets (hl : 2 ≤ l.val) (ht : 0 < τ) (h : ChangeTest l τ 2) :
    Uniform l τ 3 ∧ Uniform l τ 4 := pair_jets hl ht ((test_iff ht).mp h)

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
