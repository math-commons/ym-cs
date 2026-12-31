import JetWordTail
import LocalJetResponse
/-!
# Polynomial tail for a spatially weighted connected pair

The original support and disk assumptions suffice. Both the spatial
price on the background series and the distance saving survive.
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


include dim row hit nn inc diam rate hs hr

theorem pair_tail (N : ℕ) :
    let c := fun m => if N ≤ highOrder V m then localCost V P j tag v s μ p L σ m else 0
    Summable c ∧ (∑' m, c m) ≤
      Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) * (radiusCost P N * P.t)^N := by
  intro c
  let z := Real.exp (-(ρ*dist (p (j 1)) (p (j 0))))
  let core := fun m => ‖jet V P s μ (active j {0,1}) (j 0) m‖
  have h : Summable (fun m => if N ≤ highOrder V m then core m else 0) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) (size V P j s μ dim row).1
    · split <;> first | exact norm_nonneg _ | exact le_rfl
    · split <;> first | exact le_rfl | exact norm_nonneg _
  have cp := (pair_cost V P j tag v s μ dim row hit nn inc diam rate hs hr).1
  have q : Summable c := by
    have nn' (m) : 0 ≤ localCost V P j tag v s μ p L σ m :=
      mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    exact Summable.of_nonneg_of_le (fun m => by dsimp only [c]; split <;> first | exact nn' _ | exact le_rfl)
      (fun m => by dsimp only [c]; split <;> first | exact le_rfl | exact nn' _) cp
  refine ⟨q,(q.tsum_le_tsum (fun m => ?_) (h.mul_left z)).trans ?_⟩
  · dsimp only [c]
    split
    · exact priced V P j tag v s μ dim row hit nn inc diam rate hs hr _
    · simp
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (polynomial_tail V P s μ dim row (mark_mem j) N)
    (Real.exp_pos _).le

#print axioms pair_tail
end YMCS.Curvature.Jet
end
