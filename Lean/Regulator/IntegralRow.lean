import TorusIteration

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Occurrence CountableRows Vertices MeasureTheory Evaluation
noncomputable section
open Ward Ward.Path Ward.Link Torus OutputRow

abbrev InputValue (H : Shape) := Value (Letter H →₀ ℕ)

/-- The removed scalar, the new family and the factor before
taking the logarithm are fixed by a common set of input arrays. -/
inductive IntegralRow {s : ℝ} (hs : 0 < s) (ρ C : ℝ) {H : Shape} :
    Family H → ℂ → (InputValue H → ℂ) → Prop where
  | high {ι α J E Y A : Type} [LinearOrder ι] [Fintype ι] [DecidableEq α] [Countable α]
      [Fintype A] [DecidableEq A] [DecidableEq Y] [PseudoMetricSpace Y] [Finite Y]
      [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E)
      [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3) (slack : P.t < P.u)
      (γ : α → J →₀ ℕ) (v : α → ℂ) {D : α → ℝ} {σ : ℝ} {p : ι → Y}
      {L : α → Finset Y} {q : J → Y} (lift : Y → Point H 1) (T : J → Series (Letter H))
      (ht : ∀ j, cost (w (locate ∘ tail) hs.le {lift (q j)}) (T j) ≤ 1)
      (hlift : ∀ i j, s * dist (lift i) (lift j) ≤ σ * dist i j)
      (uses : ∀ i, ∀ j ∈ (γ i).support, q j ∈ L i)
      (cell : ι → Site H) (site : ∀ x, lift (p x) = locate (cell x))
      (det : Site H → Series (Letter H))
      (hd : ∀ y, cost (w (locate ∘ tail) hs.le {locate y}) (det y) ≤ C)
      (pack : ∀ y, (univ.filter (fun x => cell x = y)).card * (P.t/P.u)^2 ≤ 1)
      {c M : ℝ} {N k : ℕ} {y : α → A} {d : ι → A → ℝ} {b : α → ℝ}
      (B : RootCount.Budget V P σ c N k M y d b D)
      (nn : ∀ i, 0 ≤ D i) (inc : ∀ i, ∀ j ∈ V.S i, p j ∈ L i)
      (diam : ∀ i, ∀ z ∈ L i, ∀ z' ∈ L i, dist z z' ≤ D i)
      (hv : ∀ i, ‖v i‖ * Real.exp (σ * D i) ≤ 1)
      (physical : Physical V) (dd : ∀ y, Gauge (det y) ρ) (rot : Match V P γ T v ρ) :
      IntegralRow hs ρ C (birth V P μ γ T det cell v)
        (scalar det cell (fun x => subst (output V P μ γ v x) T))
        (fun u => Complex.exp (∑ y, evaluate u (det y)) *
           actual V P μ univ (TaylorLog.decorate γ (fun j => evaluate u (T j)) v))

theorem IntegralRow.proof {s ρ C : ℝ} {hs : 0 < s} {H : Shape} {F : Family H}
    {z : ℂ} {Z : InputValue H → ℂ} (a : IntegralRow hs ρ C F z Z) :
    Stored hs ρ (C+1) F ∧
    ∀ u, Complex.exp (z + ∑ y, evaluate u (F y)) = Z u := by
  cases a with
  | high V P μ dim slack γ v lift T ht hlift uses cell site det hd pack B nn inc diam hv ph dd rot =>
    exact store V P μ dim slack γ lift hs ht hlift uses cell site det hd pack B nn inc
      diam hv ph dd rot

end
end YMCS.AnalyticHistory
