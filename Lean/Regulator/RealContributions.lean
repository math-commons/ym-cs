import RealDomains

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Occurrence CountableRows Vertices MeasureTheory Evaluation
noncomputable section
open Ward Ward.Path Ward.Link Torus OutputRow

open Filter
open scoped Topology

/-- On a real domain the deterministic contribution and only the
unmasked high exponential have to be matched. -/
theorem single {s : ℝ} (hs : 0 < s) (ρ C : ℝ) {H : Shape} (B₀ : Domain H)
    {ι α J E Y A : Type} [LinearOrder ι] [Fintype ι] [DecidableEq α] [Countable α]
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
      (physical : Physical V) (dd : Invariant B₀ ρ det)
      (rot : ∀ a w, Related B₀ ρ a w →
        Rotated V P (decorated γ T v a) (decorated γ T v w)) :
    let F := birth V P μ γ T det cell v
    IntegralRow hs ρ C F
        (scalar det cell (fun x => subst (output V P μ γ v x) T))
        (fun u => Complex.exp (∑ y, evaluate u (det y)) *
          actual V P μ univ (TaylorLog.decorate γ (fun j => evaluate u (T j)) v)) ∧
    Invariant B₀ ρ F := by
  have germ : Match V P γ T v ρ := by
    intro c
    filter_upwards [local_pairs B₀ ρ c] with p he
    exact rot _ _ he
  refine ⟨.high V P μ dim slack γ v lift T ht hlift uses cell site det hd pack B nn inc diam
    hv physical dd.germ germ,?_⟩
  intro a w pair
  have ok (i) : ‖v i‖ ≤ 1 := (le_mul_of_one_le_right (norm_nonneg (v i))
    (Real.one_le_exp (mul_nonneg B.rate.le (nn i)))).trans (hv i)
  have small (j) : ‖T j‖ ≤ 1 := (boundNorm _ _).trans (ht j)
  exact OutputRow.pairs V P μ dim (RootCount.row B) slack γ ok T small det cell
    physical pair.1 pair.2.1 (dd _ _ pair) (rot _ _ pair)

end
end YMCS.AnalyticHistory
