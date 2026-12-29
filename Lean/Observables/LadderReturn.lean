import LadderPath

/-!
# Uniform selection of actual histories and their original trace denominators
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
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

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}


variable {W : Laws N} {I₀ J₀ : Laws M}

lemma observed_trace (l : ℕ+) (τ : ℝ) (k : ℤ) (n : ℕ) (F : ℝ) (M : Shape) :
    (observed l τ k n F M).trace = Z (inputGrid l n M) (F*l.val^n) k := by
  induction n generalizing F M with
  | zero => rw [pow_zero,mul_one]; rfl
  | succ n ih =>
    have h (I : Laws (fine l M)) {s : ℝ} (a : 0 ≤ s) :
        (I.out (Comparison.Cut.whole l M) a).trace = I.trace := Comparison.Cut.exact a I.ia
    rw [observed,h,ih,show l.val*F*l.val^n = F*(l.val:ℝ)^(n+1) by rw [pow_succ];ring]
    rfl

lemma GridReceipt.weight (r : GridReceipt p γ K A C ρ n F W I₀ J₀) :
    0 < ‖I₀.trace‖ ∧ ∀ t, relativeMass l k M F n t = t/‖I₀.trace‖ := by
  have e := r.pos
  rw [observed_identify r.history]
  refine ⟨observed_mass _ _ _ _ _ e,fun t => ?_⟩
  rw [relativeMass,observed_trace]
  exact congrArg (t / ·) (Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k (inputGrid l n M)).symm

lemma GridReceipt.cap (r : GridReceipt p γ K A C ρ n F W I₀ J₀) (g : 0 < ρ)
    (due : massPrice p A C F M ≤ x) (save : exp (-(reduced l ρ/8*F)) ≤ exp (-(8*x))) :
    CapBudget (observed l τ k n F M) (J₀.inner p.r₀) x := by
  have h := r.weight
  have e := r.paid.events _ (relax_test r.rare (mul_le_mul_of_nonneg_right (reduced_le l g) r.pos.le))
  rw [← observed_identify r.history]
  refine ⟨norm_pos_iff.mp h.1,?_,?_⟩
  · apply (div_le_div_of_nonneg_right (J₀.inner_mass _) h.1.le).trans
    rw [← h.2]
    exact r.paid.mass.trans (exp_le_exp.mpr due)
  · apply (div_le_div_of_nonneg_right (I₀.inner_diff J₀ _) h.1.le).trans
    rw [add_div,← h.2,← h.2,two_mul]
    exact (add_le_add r.paid.error e).trans (add_le_add save save)

def HasLadders (p : Setup l τ k) (γ K V C ρ : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ F : ℝ in atTop,
    ∀ M, WindowSize a V F M → ∀ n, ∃ (N : Shape) (W : Laws N) (Y : Field M → ℝ) (I J : Laws M),
      Nonempty (Ladder p γ K A C ρ W n (M:=M) F Y I J)

lemma HasLadders.returns (g : 0 < ρ) (u : HasLadders p γ K V C ρ) :
    ReturnControl p γ K V (reduced l ρ) C := by
  intro a b
  obtain ⟨A,v,e⟩ := u a b
  refine ⟨A,v,?_⟩
  filter_upwards [e] with F f M h n x t paid
  obtain ⟨_,_,_,_,J,⟨w⟩⟩ := f M h n
  exact ⟨J,w.here.analytic,w.here.cap g paid t⟩

theorem select_ladders (s : PressureWindow p (p.dataAt γ K) σ T₀) (j₀ : 0 < σ)
    {K₀ : ℝ} {m' : ℕ+} (ready : ReadyAlong p (p.dataAt γ K) m' D C E K₀)
    (hl : 32 ≤ l.val) (ht : 0 < τ) (g : 0 < ρ) (rg : RateRange p m ρ) :
    ∃ V : ℝ, 0 < V ∧ HasLadders p γ K V (p.rate D) ρ := by
  obtain ⟨V,w,t⟩ := all_grids s j₀ ready hl g rg
  refine ⟨V,w,fun a ha => ?_⟩
  obtain ⟨A,u,e⟩ := t a ha
  refine ⟨A,u,?_⟩
  filter_upwards [e] with F h M size n
  have q := h _ le_rfl M size
  obtain ⟨z,_,m₁,b,_,run,pre,get⟩ := ready.2.1 n M F q.large
  obtain ⟨book,_,prices,_,sharp,seq,seen⟩ := run
  obtain ⟨I,J,T,plan,loc,en,_⟩ := seen n le_rfl
  obtain ⟨ad,ball⟩ := get (by rw [m₁]; exact q.enough) book I J T plan prices loc
  subst M F
  exact ⟨_,_,_,I,J,build_ladder plan prices seq sharp le_rfl ready.1 pre (by omega)
    ht g en (ball _ le_rfl) ad h le_rfl size⟩

#print axioms observed_trace
#print axioms GridReceipt.weight
#print axioms GridReceipt.cap
#print axioms HasLadders.returns
#print axioms select_ladders

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
