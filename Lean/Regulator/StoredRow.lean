import EnteredLog
import GaugedAddition
import GaugeInterval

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

open AbsoluteComposition Ward Ward.Link Ward.Path Torus Torus.Cells
variable {H : Shape} (lift : Y → Point H 1) {T : J → Series (Letter H)}
    {s ρ : ℝ} (hs : 0 < s) (hρ : ρ ≠ 0)
    (ht : ∀ j, cost (w (locate ∘ tail) hs.le {lift (q j)}) (T j) ≤ 1)

variable (hlift : ∀ i j, s * dist (lift i) (lift j) ≤ σ * dist i j)
    (uses : ∀ i, ∀ j ∈ (γ i).support, q j ∈ L i)

def Stored (hs : 0 < s) (ρ C : ℝ) (F : Site H → Series (Letter H)) :=
  (∀ y, cost (w (locate ∘ tail) hs.le {locate y}) (F y) ≤ C) ∧
  (∀ y, Scalar.value (F y) 0 = 0) ∧ (∀ y, Gauge (F y) ρ)

include dim slack ht hlift uses

theorem store (cell : ι → Site H) (site : ∀ x, lift (p x) = locate (cell x))
    (det : Site H → Series (Letter H))
    {C : ℝ} (hd : ∀ y, cost (w (locate ∘ tail) hs.le {locate y}) (det y) ≤ C)
    (pack : ∀ y, (univ.filter (fun x => cell x = y)).card * (P.t/P.u)^2 ≤ 1)
    {A : Type*} [Fintype A] [DecidableEq A]
    {c M : ℝ} {N k : ℕ} {y : α → A} {d : ι → A → ℝ} {b : α → ℝ}
    (B : RootCount.Budget V P σ c N k M y d b D)
    (nn : ∀ i, 0 ≤ D i) (inc : ∀ i, ∀ j ∈ V.S i, p j ∈ L i)
    (diam : ∀ i, ∀ z ∈ L i, ∀ z' ∈ L i, dist z z' ≤ D i)
    (hv : ∀ i, ‖v i‖ * exp (σ * D i) ≤ 1)
    (physical : Physical V) (dd : ∀ y, Gauge (det y) ρ) (rot : Match V P γ T v ρ) :
    let F := birth V P μ γ T det cell v
    let R := fun x => subst (output V P μ γ v x) T
    Stored hs ρ (C+1) F ∧
    ∀ u : Value (Letter H →₀ ℕ),
      Complex.exp (scalar det cell R + ∑ y, evaluate u (F y)) =
        Complex.exp (∑ y, evaluate u (det y)) *
          actual V P μ univ (TaylorLog.decorate γ (fun j => evaluate u (T j)) v) := by
  obtain ⟨paid,rep⟩ := enter V P μ dim slack γ (locate ∘ tail) lift hs.le ht hlift uses
    cell locate site det hd pack B nn inc diam hv
  have ok (i) : ‖v i‖ ≤ 1 := (le_mul_of_one_le_right (norm_nonneg (v i))
    (one_le_exp (mul_nonneg B.rate.le (nn i)))).trans (hv i)
  have small (j) : ‖T j‖ ≤ 1 := (boundNorm _ _).trans (ht j)
  have h := born V P μ dim (RootCount.row B) slack γ ok T small det cell physical dd rot
  exact ⟨⟨paid,fun i => (h i).1,fun i => (h i).2⟩,rep⟩

end
end YMCS.OutputRow
