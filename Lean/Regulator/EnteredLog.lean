import FreshSeries
namespace YMCS.OutputRow
open AnalyticHistory Finset Real Occurrence OccurrenceRange Masked RootSplit CountableRows Vertices
open MeasureTheory Activities RootError LocalRoot
open AbsoluteSeries Evaluation SpatialCost RowSubstitution
open scoped Classical
noncomputable section

variable {α J Y : Type*}

variable {ι E : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α]
    [DecidableEq Y] [PseudoMetricSpace Y] [Finite Y] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E)
    [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3) (row : Row V P)
    (slack : P.t < P.u) (γ : α → J →₀ ℕ) {v v' : α → ℂ} {D : α → ℝ}
    {σ ν ε r : ℝ} {p : ι → Y} {L : α → Finset Y} {q : J → Y}

open AbsoluteComposition
variable {Z I : Type*} [PseudoMetricSpace Z] [Finite Z] (a : I → Z)
    (lift : Y → Z) {T S : J → Series I} {s : ℝ} (hs : 0 ≤ s)
    (ht : ∀ j, cost (w a hs {lift (q j)}) (T j) ≤ 1)

variable (hlift : ∀ i j, s * dist (lift i) (lift j) ≤ σ * dist i j)
    (uses : ∀ i, ∀ j ∈ (γ i).support, q j ∈ L i)

include dim slack ht hlift uses


theorem enter {K : Type*} [Fintype K] [DecidableEq K]
    (cell : ι → K) (root : K → Z) (site : ∀ x, lift (p x) = root (cell x))
    (det : K → Series I) {C : ℝ} (hd : ∀ y, cost (w a hs {root y}) (det y) ≤ C)
    (pack : ∀ y, (univ.filter (fun x => cell x = y)).card * (P.t/P.u)^2 ≤ 1)
    {A : Type*} [Fintype A] [DecidableEq A]
    {c M : ℝ} {N k : ℕ} {y : α → A} {d : ι → A → ℝ} {b : α → ℝ}
    (B : RootCount.Budget V P σ c N k M y d b D)
    (nn : ∀ i, 0 ≤ D i) (inc : ∀ i, ∀ j ∈ V.S i, p j ∈ L i)
    (diam : ∀ i, ∀ z ∈ L i, ∀ z' ∈ L i, dist z z' ≤ D i)
    (hv : ∀ i, ‖v i‖ * exp (σ * D i) ≤ 1) :

    let R := fun x => subst (output V P μ γ v x) T
    (∀ y, cost (w a hs {root y}) (fresh det cell R y) ≤ C+1) ∧
    ∀ u : Value (I →₀ ℕ),
      Complex.exp (scalar det cell R + ∑ y, evaluate u (fresh det cell R y)) =
        Complex.exp (∑ y, evaluate u (det y)) *
          actual V P μ univ (TaylorLog.decorate γ (fun j => evaluate u (T j)) v) := by
  obtain ⟨price,val⟩ := through V P μ dim slack γ a lift hs ht hlift uses B nn inc diam hv
  intro R
  refine ⟨small det cell R (fun y => w a hs {root y}) hd ?_ pack,fun u => ?_⟩
  · intro x
    rw [← site]
    exact price _
  · rw [regroup,Complex.exp_add,val]

end
end YMCS.OutputRow
