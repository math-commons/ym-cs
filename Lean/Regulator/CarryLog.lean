import LogPrice
import Rebase
import SeriesCompose
import CommonRadius

namespace YMCS.OutputRow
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

include dim slack ht hlift uses

theorem through {A : Type*} [Fintype A] [DecidableEq A]
    {c M : ℝ} {N k : ℕ} {y : α → A} {d : ι → A → ℝ} {b : α → ℝ}
    (B : RootCount.Budget V P σ c N k M y d b D)
    (nn : ∀ i, 0 ≤ D i) (inc : ∀ i, ∀ j ∈ V.S i, p j ∈ L i)
    (diam : ∀ i, ∀ z ∈ L i, ∀ z' ∈ L i, dist z z' ≤ D i)
    (hv : ∀ i, ‖v i‖ * exp (σ * D i) ≤ 1) :
    (∀ x, cost (w a hs {lift (p x)}) (subst (output V P μ γ v x) T) ≤ (P.t/P.u)^2) ∧
    ∀ u : Value (I →₀ ℕ), Complex.exp (∑ x, evaluate u (subst (output V P μ γ v x) T)) =
      actual V P μ univ (TaylorLog.decorate γ (fun j => evaluate u (T j)) v) := by
  have hy (i) : ‖v i‖ ≤ 1 := (le_mul_of_one_le_right (norm_nonneg (v i))
    (one_le_exp (mul_nonneg B.rate.le (nn i)))).trans (hv i)
  have g := RootCount.row B
  refine ⟨fun x => ?_,carried V P μ dim g slack γ a lift hs ht hy⟩
  have e := AbsoluteComposition.move a hs q B.rate.le {p x} lift (output V P μ γ v x) T hlift ht
  rw [Set.image_singleton] at e
  exact e.trans (price V P μ dim g slack γ uses x B.rate.le nn inc diam hv)

include row in
theorem both (x : ι) (G : LocalRoot.Geometry V.S p L x v v' D r)
    (H : Change v v' D (σ+ν) ε) (hσ : 0 ≤ σ) (hn : 0 ≤ ν)
    {δ θ : ℝ} (room : θ < 1) (he : 0 ≤ δ)
    (hS : ∀ i, cost (w a hs {lift (q i)}) (S i) ≤ θ)
    (hd : ∀ i, cost (w a hs {lift (q i)}) (S i - T i) ≤ δ) :
    cost (w a hs {lift (p x)}) (subst (output V P μ γ v x) S -
      subst (output V P μ γ v' x) T) ≤
      (P.t/P.u)^2 * (δ/(1-θ)) + ε * exp (-(ν*r)) * (P.t/P.u)^2 := by
  have hv (i) : ‖v i‖ * exp (σ * D i) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hn) (G.nn i))) (norm_nonneg _))
      (H.full _)
  have first := vary a hs q hσ {p x} lift (output V P μ γ v x) T S hlift room he hS ht hd
  have last := AbsoluteComposition.move a hs q hσ {p x} lift
    (output V P μ γ v x - output V P μ γ v' x) T hlift ht
  have ok (i) : ‖T i‖ ≤ 1 := (boundNorm _ _).trans (ht i)
  have eq (F G : Series J) : subst (F-G) T = subst F T - subst G T := map_sub (action T ok) _ _
  rw [Set.image_singleton] at first
  rw [Set.image_singleton,eq] at last
  have h1 := sub_pos.mpr room
  have h2 := price V P μ dim row slack γ uses x hσ G.nn G.inc G.diam hv
  have h3 := difference V P μ dim row slack γ uses x G H hσ hn
  rw [← sub_add_sub_cancel _ (subst (output V P μ γ v x) T)]
  exact (addCost _ _ _).trans (add_le_add (first.trans
    (mul_le_mul_of_nonneg_right h2 (by positivity))) (last.trans h3))

end
end YMCS.OutputRow
