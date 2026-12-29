import DepthCoordinates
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

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
variable {G : Shape}
open VacuumDensity VacuumDensity.Mixed VacuumDensity.Mixed.Susceptibility YMCS.Variation
open YMCS.Variation.Depth YMCS.Stationary YMCS.Stationary.Reduced
variable {t : ℝ}

variable {r s : ℕ → Transition l τ M} {c : ℝ}

def readTotal (x : YMCS.AnalyticHistory.Family M) := evaluateReal (∑ i, x i)

lemma read_eq (x : YMCS.AnalyticHistory.Family M) {u : Vars M} (b : Propagation.Box u) :
    readTotal x u = sumAt x u := by
  rw [readTotal,eval_eq _ _ b,sum_value _ b,← Scalar.read _ _ b]
  rfl

lemma read_smooth (x : YMCS.AnalyticHistory.Family M) : ContDiffAt ℝ ω (readTotal x) 0 :=
  analytic_eval _ (by simp)

lemma Live.paid (h : Live p D x) : ‖∑ i, x i‖ ≤ Forest.count M*D :=
  sum_paid _ (fun i => (boundNorm _ _).trans (h.1.1 i))

lemma Live.run_paid (h : Live p D a) (S : YMCS.AnalyticHistory.Map (fine l M) M) :
    ‖∑ i, S.run a i‖ ≤ 2*(Forest.count (fine l M)*D) := by
  let z := fun i => subst (a i) S.rows
  have e : ∑ i, S.run a i = YMCS.AnalyticHistory.trim (∑ i, z i) := by
    have j (y) : S.run a y = YMCS.AnalyticHistory.trim
        (∑ i ∈ univ.filter (fun i => S.dest i = y), z i) := by
      rw [fromRow]
      apply congrArg
      refine sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp only [mem_filter]
    simp_rw [j]
    rw [← map_sum,sum_fiberwise]
  rw [e,trim_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_atom,two_mul]
  have b : ‖∑ i, z i‖ ≤ Forest.count (fine l M)*D := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ =>
      (exists_action S.rows S.bound (a i)).2.trans ((boundNorm _ _).trans (h.1.1 i))).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul,card_univ]
    rfl
  have q : ‖entry 0 (∑ i, z i)‖ ≤ ‖∑ i, z i‖ := by
    simpa using AbsoluteSeries.selection (∑ i, z i) {0}
  exact add_le_add b (q.trans b)

lemma Physical.transport_germ (w : Physical p n M F S g) (gate : Gate p.t)
    (hf : 0 < F) (ha : Live p D a) :
    ∃ s : Transition l τ M, s.old.n = n ∧
      readTotal (S.run a) =ᶠ[𝓝 0] readTotal a ∘ rawAngles p.t s := by
  obtain ⟨U,inv⟩ := ha.2
  have z := at_center S a ((w.accounts hf).1.fixes gate.pos) ha.1.2.1
  cases w with
  | @intro β C A S g _ B T stage ok cut temp bill data =>
    let s : Transition l τ M := ⟨⟨n,β,C,A,stage⟩,B,ok⟩
    refine ⟨s,rfl,?_⟩
    obtain ⟨G₁,G₂,G₀,V,L,H₀,H₂,Λ,C₁,w,pt,ht,_,hl,eq,k,le,i,b,c,lift,_,_,d,rfl⟩ := data
    filter_upwards [stationary_angles lift i U,rawAngles_germ s gate,Propagation.boxes]
      with u e v hu
    obtain ⟨y,q,r⟩ := e hu
    rw [v] at q
    have h := value_plus S a 0 (u := u) (v := y) ⟨hu,q.1,r⟩
    rw [z,zero_add,add_zero] at h
    have k : rowSum a y = rowSum a (rawAngles p.t s u) :=
      sum_congr rfl fun j _ => inv _ _ q j
    rw [Function.comp_apply,read_eq _ hu,read_eq _ q.2.1]
    have a₀ : rowSum (0 : YMCS.AnalyticHistory.Family M) u = 0 :=
      sum_eq_zero fun _ _ => by rw [Pi.zero_apply,← Scalar.read _ _ hu,map_zero]
    rw [a₀,add_zero] at h
    exact h.trans k

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
