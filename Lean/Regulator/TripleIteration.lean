import ThreeDisk
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}
variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : ∀ k : ℤ, Grid l s₁.disk.data.pos t k (k.natAbs*C₁)) (p : 0 ≤ T₀)

open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {a : ℝ} {w₀ : ℕ}

variable {z₀ : ℕ → Level}

/-- Common cut, regularity and witness of the true uncut integral.
Every identity for the retained densities refers to the same ledger. -/
def PhysicalAt (s₁ s₂ : Scale l m₁ H₁) (R K t a d q τ : ℝ)
    (cuts : ℕ → ℝ) (k : ℤ) (i : ℕ) (u : Ledger z₀) :=
  ∃ I J T, RecordedRun (Recorded t a d k u) s₁ s₂ R K t a τ cuts
      (z₀ 0).grid (z₀ 0).coupling k i (z₀ i) I J T ∧
    J.Regular ∧ J.good ∧ (I.sub J).good ∧
    (∫ V, I.a V ∂prior (z₀ i).grid) = YMCS.Torus.Z (z₀ 0).grid (z₀ 0).coupling k ∧
    (∀ V, Small q V → ∀ j, component J j V ≠ 0 ∧ T.val j V = component J j V) ∧
    Expanded t a d k i (z₀ i) (u.rows i) (u.scalar i) J

def Realization (s₁ s₂ : Scale l 1 1) (R K t a d q τ L T C₂ C₃ : ℝ) (k : ℤ)
    (n : ℕ) (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))) (cuts : ℕ → ℝ) :=
  ∃ u : Ledger z, u.W = W ∧ u.Balanced s₂ t L T n ∧
    Priced u s₂.disk.data.pos t C₂ C₃ n ∧
    Axial.Sharp l u C₂ C₃ n ∧
    ∀ i ≤ n, PhysicalAt s₁ s₂ R K t a d q τ cuts k i u

/-- All three actual retained laws on one patch, with a common
positive multiplier, the complex partial sums in Ledger.scalar and the
centered discrepancy price C₃/β and scalar increment price C₄/β²
at every prefix. -/
def TripleIteration (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (s₁ s₂ : Scale l 1 1) (R K t a d q ε L T C₂ C₃ : ℝ),
    0 ≤ C₂ ∧ 0 ≤ C₃ ∧
    0 < t ∧ 0 < a ∧ a < d ∧ d < 1 ∧ 0 < q ∧ 0 < ε ∧ Inscribed t a q ∧
    ∀ (n : ℕ) (M : Shape) (β : ℝ), 0 < β → (Real.sqrt β)⁻¹ ≤ ε →
    ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      let run := Realization s₁ s₂ R K t a d q τ L T C₂ C₃ k n z W
      (∀ cuts, Propagation.Assembly.Moving.Sequence.Cut ε n z cuts → run cuts) ∧
      (∀ δ, (Real.sqrt β)⁻¹ ≤ δ → δ ≤ ε → run (fun _ => δ)) ∧
      ∀ B, 1 ≤ B → B*(Real.sqrt β)⁻¹ ≤ ε →
      let cuts := fun i => B * temperature (z (i+1))
      (∀ i < n, cuts i / temperature (z (i+1)) = B) ∧ run cuts

theorem triple_iteration (h : ThreeDisk l τ L₀) (k : ℤ) : TripleIteration l τ k := by
  obtain ⟨C₁,_,A₀,α,D,J,δ,m,Λ,D₁,E,q,p,g⟩ := h
  obtain ⟨R,D₀,σ,b₀,κ,_,b,_,f⟩ := g α p le_rfl
  obtain ⟨s₁,_,K,H,_,_,z⟩ := f 1 1 zero_lt_one zero_lt_one
  obtain ⟨ρ,e⟩ := z.exists
  obtain ⟨t₁,_,_,s₂,_,_,_,r⟩ := e b₀ b le_rfl
  let L := addAll s₁ α q C₁ k
  let T := Propagation.Assembly.Moving.Sequence.target l s₂.r H 0 L
  obtain ⟨a,d,ε,C₂,C₃,h₂,h₃,j,w,u,o,_,i⟩ := r k
  obtain ⟨y,k₀,ins⟩ := inscribe t₁ j
  refine ⟨s₁,s₂,R,K,_,a,d,y,ε,L,T,C₂,C₃,h₂,h₃,t₁,j,w,u,k₀,o,ins,?_⟩
  intro n M β hp c
  obtain ⟨v,S,W,e₀,e₁,prev,_,_,_,i₀⟩ := i n M β hp c
  have t (i : ℕ) (h : i < n) :=
    monotone_temperature p prev (by rw [e₁]; exact hp) (i+1) h
  have bound (i : ℕ) (h : i < n) : temperature (v (i+1)) ≤ (Real.sqrt β)⁻¹ := by
    have g := (t i h).2
    unfold temperature at g
    rw [e₁] at g
    exact g
  refine ⟨v,W,e₀,e₁,fun i hi => by rw [past_coupling p prev i hi,e₁],?_⟩
  intro run
  have realize (cuts) (ok : Propagation.Assembly.Moving.Sequence.Cut ε n v cuts) :
      run cuts := by
    obtain ⟨u,hW,pay,low,sharp,seen⟩ := i₀ cuts ok
    refine ⟨u,hW,pay,low,sharp,?_⟩
    intro j hj
    obtain ⟨I,J,T,run,exp⟩ := seen j hj
    obtain ⟨tag,reg,good,sub,mass⟩ := run.forget.identifies
    refine ⟨_,_,_,run,reg,good,sub,mass,?_,exp⟩
    intro V small i
    obtain ⟨x,g,rfl⟩ := ins small
    exact ⟨(exp i).1.2 _ (g.trans_lt w),(tag _ ⟨x,by simpa using g,rfl⟩ i).symm⟩
  refine ⟨realize,fun δ lo hi => realize _ (fun j hj => ⟨(bound j hj).trans lo,hi⟩),?_⟩
  intro B hb lim cut
  refine ⟨fun i hi => mul_div_cancel_right₀ _ (t i hi).1.ne',realize _ ?_⟩
  intro i hi
  exact ⟨le_mul_of_one_le_left (t i hi).1.le hb,
    (mul_le_mul_of_nonneg_left (bound i hi) (zero_le_one.trans hb)).trans lim⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
