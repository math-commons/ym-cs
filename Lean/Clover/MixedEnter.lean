import MixedOutput
/-!
# Substitution into the low field and grouping by coarse site

We reuse the corresponding upstream constructions with the mixed row
estimate. All supports, coefficients, values and integrals are unchanged.
-/
set_option autoImplicit false
namespace YMCS.Mixed
open OutputRow AnalyticHistory
open Finset Real Occurrence OccurrenceRange Masked RootSplit CountableRows Vertices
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

/- The normalized variables used by a later scale need not be single
letters. This is the actual complex integral at all their values. -/
omit [DecidableEq α] [DecidableEq Y] [PseudoMetricSpace Y] [Finite Y] in
include dim row slack ht in
theorem carried (hv : ∀ i, ‖v i‖ ≤ 1) (u : Value (I →₀ ℕ)) :
    Complex.exp (∑ x, evaluate u (subst (output V P μ γ v x) T)) =
      actual V P μ univ (TaylorLog.decorate γ (fun j => evaluate u (T j)) v) := by
  have ok (j) : ‖evaluate u (T j)‖ ≤ 1 :=
    (contract u (T j)).trans ((boundNorm _ _).trans (ht j))
  have same (x : ι) := AbsoluteComposition.eval a hs Set.univ (lift ∘ q)
    (output V P μ γ v x) T (fun _ => Set.mem_univ _) ht u
    (character _ ok) (fun i => (Occurrence.point _ ok i).symm)
  simp_rw [same]
  exact identify V P μ dim row slack γ hv _ ok

variable (hlift : ∀ i j, s * dist (lift i) (lift j) ≤ σ * dist i j)
    (uses : ∀ i, ∀ j ∈ (γ i).support, q j ∈ L i)

include dim row slack ht hlift uses

theorem through (rate : 0 < σ)
    (nn : ∀ i, 0 ≤ D i) (inc : ∀ i, ∀ j ∈ V.S i, p j ∈ L i)
    (diam : ∀ i, ∀ z ∈ L i, ∀ z' ∈ L i, dist z z' ≤ D i)
    (hv : ∀ i, ‖v i‖ * exp (σ * D i) ≤ 1) :
    (∀ x, cost (w a hs {lift (p x)}) (subst (output V P μ γ v x) T) ≤ (P.t/P.u)^2) ∧
    ∀ u : Value (I →₀ ℕ), Complex.exp (∑ x, evaluate u (subst (output V P μ γ v x) T)) =
      actual V P μ univ (TaylorLog.decorate γ (fun j => evaluate u (T j)) v) := by
  have hy (i) : ‖v i‖ ≤ 1 := (le_mul_of_one_le_right (norm_nonneg (v i))
    (one_le_exp (mul_nonneg rate.le (nn i)))).trans (hv i)
  have g := row
  refine ⟨fun x => ?_,carried V P μ dim g slack γ a lift hs ht hy⟩
  have e := AbsoluteComposition.move a hs q rate.le {p x} lift (output V P μ γ v x) T hlift ht
  rw [Set.image_singleton] at e
  exact e.trans (price V P μ dim g slack γ uses x rate.le nn inc diam hv)

theorem enter {K : Type*} [Fintype K] [DecidableEq K]
    (cell : ι → K) (root : K → Z) (site : ∀ x, lift (p x) = root (cell x))
    (det : K → Series I) {C : ℝ} (hd : ∀ y, cost (w a hs {root y}) (det y) ≤ C)
    (pack : ∀ y, (univ.filter (fun x => cell x = y)).card * (P.t/P.u)^2 ≤ 1)
    (rate : 0 < σ)
    (nn : ∀ i, 0 ≤ D i) (inc : ∀ i, ∀ j ∈ V.S i, p j ∈ L i)
    (diam : ∀ i, ∀ z ∈ L i, ∀ z' ∈ L i, dist z z' ≤ D i)
    (hv : ∀ i, ‖v i‖ * exp (σ * D i) ≤ 1) :

    let R := fun x => subst (output V P μ γ v x) T
    (∀ y, cost (w a hs {root y}) (fresh det cell R y) ≤ C+1) ∧
    ∀ u : Value (I →₀ ℕ),
      Complex.exp (scalar det cell R + ∑ y, evaluate u (fresh det cell R y)) =
        Complex.exp (∑ y, evaluate u (det y)) *
          actual V P μ univ (TaylorLog.decorate γ (fun j => evaluate u (T j)) v) := by
  obtain ⟨price,val⟩ := through V P μ dim row slack γ a lift hs ht hlift uses rate nn inc diam hv
  intro R
  refine ⟨small det cell R (fun y => w a hs {root y}) hd ?_ pack,fun u => ?_⟩
  · intro x
    rw [← site]
    exact price _
  · rw [regroup,Complex.exp_add,val]


#print axioms through
#print axioms enter
end
end YMCS.Mixed
