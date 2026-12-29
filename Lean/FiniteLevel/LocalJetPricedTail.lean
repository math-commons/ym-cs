import LocalJetResponse
/-!
# High-degree remainder with both the series weight and the anchor separation
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Occurrence YMCS.TagMoment YMCS.TagStep
open YMCS.MarkedIntegral YMCS.Marked.Rows MeasureTheory
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (j : Fin 2 ↪ ι)
  (tag : α → Option (Fin 2)) (v : α → ℂ)

variable [LinearOrder ι] [Fintype ι] (s : Spare P)
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Countable α]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (dim : Module.finrank ℝ E = 3) (row : Row V (twice P s)) (hv : ∀ a, ‖v a‖ ≤ 1)
  (hit : Support V j tag)
open YMCS.LocalRoot YMCS.RootError
variable {Y : Type} [DecidableEq Y] [PseudoMetricSpace Y]
  {p : ι → Y} {L : α → Finset Y} {D : α → ℝ} {σ ρ : ℝ}
  (nn : ∀ a, 0 ≤ D a) (inc : ∀ a, ∀ x ∈ V.S a, p x ∈ L a)
  (diam : ∀ a, ∀ y ∈ L a, ∀ z ∈ L a, dist y z ≤ D a)
  (rate : ∀ a, ‖v a‖ * Real.exp ((σ+ρ) * D a) ≤ 1)
  (hs : 0 ≤ σ) (hr : 0 ≤ ρ)
variable [DecidableEq α]


variable {a K : ℝ} (pa : 0 < a) (u : a < (half P s).u) (d : a ≤ (half P s).δ)
include dim row hit nn inc diam rate hs hr

theorem priced_tail (k : 0 ≤ K) (N : ℕ)
    (g : ∀ n, N ≤ n → Matched V P s μ pa u d (active j {0,1}) (j 0) K n) :
    (∑' m, if N ≤ highOrder V m then localCost V P j tag v s μ p L σ m else 0) ≤
      Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) * (reserve (K^3/a) 3 N * P.t^N) := by
  let z := Real.exp (-(ρ*dist (p (j 1)) (p (j 0))))
  let c := fun m => ‖jet V P s μ (active j {0,1}) (j 0) m‖
  have h : Summable (fun m => if N ≤ highOrder V m then c m else 0) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (size V P j s μ dim row).1
    · split <;> first | exact norm_nonneg _ | exact le_rfl
    · split <;> first | exact le_rfl | exact norm_nonneg _
  have cp := (pair_cost V P j tag v s μ dim row hit nn inc diam rate hs hr).1
  have q : Summable (fun m => if N ≤ highOrder V m then
      localCost V P j tag v s μ p L σ m else 0) := by
    have nn' (m) : 0 ≤ localCost V P j tag v s μ p L σ m :=
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    exact Summable.of_nonneg_of_le (fun m => by split <;> first | exact nn' _ | exact le_rfl)
      (fun m => by split <;> first | exact le_rfl | exact nn' _) cp
  refine (q.tsum_le_tsum (fun m => ?_) (h.mul_left z)).trans ?_
  · split
    · exact priced V P j tag v s μ dim row hit nn inc diam rate hs hr _
    · simp
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (full_tail V P s μ dim row (mark_mem j) pa u d k N g)
    (Real.exp_pos _).le

#print axioms priced_tail

end YMCS.Curvature.Jet
