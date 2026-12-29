import LadderBill

/-!
# A single choice of constants for every grid in a block history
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



def reduced (l : ℕ+) (ρ : ℝ) := Forest.rejectionRate l ρ / l.val

lemma reduced_pos (l : ℕ+) (h : 0 < ρ) : 0 < reduced l ρ := by
  unfold reduced Forest.rejectionRate
  positivity

lemma reduced_fix (l : ℕ+) (ρ F : ℝ) :
    reduced l ρ * (l.val*F) = Forest.rejectionRate l ρ * F := by
  unfold reduced
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma reduced_le (l : ℕ+) (h : 0 < ρ) : reduced l ρ ≤ Forest.rejectionRate l ρ :=
  div_le_self (by unfold Forest.rejectionRate; positivity) (by exact_mod_cast l.pos)

structure PreparedAt (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop)
    (D V A ρ : ℝ) (m : ℕ+) (F : ℝ) (M : Shape) : Prop where
  large : p.B ≤ F
  enough : Tall p.m M
  tall : Tall m.val M
  vol : Forest.count M ≤ V*F^3
  room : Periods p.C₃ p.r p.t p.s₂.r (1/8) M
  back : ∀ B ≥ F, Forest.ReturnRange l τ p.r₀ p.r₀ k m.val V ρ B
  save : ∃ u, Saving p D (reduced l ρ) (Forest.count M/F^3) F A u
  price : ∀ {n x}, Observed p Q M F n x → discrepancy (source l k M F n) x ≤
      A*(Forest.count M/F^3)+15*p.transport*(Forest.count M/F^3)*F
  rare : ∀ {n N} {W : Laws N} {I J : Laws M},
    Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J →
    (Forest.exterior M p.r₀).rare W I (Forest.rejectionRate l ρ*F)

theorem all_grids (s : PressureWindow p Q σ T₀) (j₀ : 0 < σ)
    {K₀ : ℝ} {m' : ℕ+} (ready : ReadyAlong p Q m' D C E K₀)
    (hl : 32 ≤ l.val) (g : 0 < ρ) (rg : RateRange p m ρ) :
    ∃ V : ℝ, 0 < V ∧ ∀ a : ℝ, 0 < a →
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ F : ℝ in atTop, ∀ B ≥ F, ∀ M, WindowSize a V B M →
      PreparedAt p Q D V A ρ m B M := by
  have h : 2 ≤ l.val := by omega
  obtain ⟨V,v,y⟩ := saving h p ready.1 (reduced_pos l g)
  obtain ⟨B,r⟩ := eventually_atTop.mp (rg.2 _ v)
  refine ⟨V,v,fun a ha => ?_⟩
  obtain ⟨A,b,t⟩ := s.quote j₀ ready h ha
  refine ⟨A,b,?_⟩
  suffices w : ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a V F M →
      PreparedAt p Q D V A ρ m F M from eventually_forall_ge_atTop.mpr w
  filter_upwards [window_room p ha v,y _ b,t,eventually_ge_atTop p.B,
    eventually_ge_atTop B,higher m.val ha,rare_cap hl g V ha rg] with F z w q f e tall out M size
  have a₁ := z M size
  have a₂ := zero_lt_one.trans_le (p.large.trans f)
  have v₁ := (div_le_iff₀ (by positivity : 0 < F^3)).mpr size.2
  refine ⟨f,a₁.1,?_,size.2,a₁.2,fun _ x => r _ (e.trans x),
    w _ (div_pos (Forest.count_pos M) (pow_pos a₂ 3)).le v₁,
    fun o => q size.1 o,fun path => out M size _ path path.process path.original.1 path.original.2.1⟩
  intro i
  exact_mod_cast tall.trans (size.1 i)

structure GridReceipt (p : Setup l τ k) (γ K A C ρ : ℝ)
    (i : ℕ) (F : ℝ) {N M : Shape} (W : Laws N) (I J : Laws M) : Prop where
  pos : 0 < F
  history : Forest.ForwardHistory l τ p.r₀ p.r₀ k i F W I J
  analytic : ReadAt p γ K M F i J
  paid : PrefixBill l τ k p A C (reduced l ρ) i F W I J
  rare : (Forest.exterior M p.r₀).rare W I (Forest.rejectionRate l ρ*F)

lemma grid_receipt (plan : Schedule (Recorded p.t p.c p.b k book) p.s₁ p.s₂ p.R p.K p.t p.c τ
      (fun _ => p.ε) (z₀ 0).grid (z₀ 0).coupling k i v I J T')
    (prices : book.Balanced p.s₂ p.t p.L p.T n)
    (seq : ∀ j < n, RowStep l (z₀ j) (z₀ (j+1)))
    (sharp : Sharp l book p.C₂ p.C₃ n) (hi : i ≤ n)
    (price : Forest.Prices p.c₀ D)
    (pre : p.dataAt γ K n z₀)
    (hl : 2 ≤ l.val) (ht : 0 < τ) (g : 0 < ρ)
    (en : Schedule.every (Energy p.C₃ p.r p.t p.s₂.r) plan)
    (ball : Schedule.every (BallTest p.C p.c₀ p.t₀) plan)
    (ad : Schedule.admits p.r₀ p.r₀ plan)
    (w : PreparedAt p (p.dataAt γ K) D V A ρ m v.coupling v.grid) :
    GridReceipt p γ K A (p.rate D) ρ i v.coupling (original z₀ k) I J := by
  have f := zero_lt_one.trans_le (p.large.trans w.large)
  have h := plan.chain ht ad
  have e := plan.evidence hl ht p.small.le price w.back le_rfl w.tall
    ((div_le_iff₀ (by positivity : 0 < v.coupling^3)).mpr w.vol) ad ball
  have b := relax_tails plan (reduced_le l g) e
  obtain ⟨u,s⟩ := w.save
  have q := w.price (x:=book.offset i) (n:=i)
    ⟨book.offset,⟨n,z₀,book,v,I,J,T',hi,rfl,rfl,rfl,pre,prices,⟨plan⟩⟩,rfl⟩
  exact ⟨f,h,⟨_,path_of_prefix pre prices hi plan⟩,
    prefix_bill plan prices seq sharp hi s price w.room en ball b q w.large,w.rare h⟩

#print axioms reduced_pos
#print axioms reduced_fix
#print axioms reduced_le
#print axioms all_grids
#print axioms grid_receipt

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
