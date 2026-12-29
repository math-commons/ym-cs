import LocalJetActual
import LocalRoot
/-!
# Deleting the second label to pay for its distance to the first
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

def dropSecond (a : α) := if tag a = some 1 then (0:ℂ) else v a

omit [Countable α] in
lemma killed (m : α →₀ ℕ) (h : tally tag 1 m = 1) :
    power (dropSecond tag v) m = 0 := by
  have u : ∃ a ∈ m.support, tag a = some 1 := by
    by_contra! b
    have g : tally tag 1 m = 0 := sum_eq_zero fun i hi => if_neg (b i hi)
    omega
  obtain ⟨a,h₁,h₂⟩ := u
  unfold power Finsupp.prod
  apply prod_eq_zero h₁
  change (dropSecond tag v a) ^ m a = 0
  rw [dropSecond,if_pos h₂,zero_pow (Finsupp.mem_support_iff.mp h₁)]

omit [LinearOrder ι] [DecidableEq Y] [Fintype ι] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Countable α] in
include hit nn inc diam in
theorem bridge :
    Geometry V.S p L (j 0) v (dropSecond tag v) D (dist (p (j 1)) (p (j 0))) := by
  refine ⟨nn,inc,diam,fun a e => Or.inr ⟨p (j 1),inc a _ ((hit a 1).mpr ?_),le_rfl⟩⟩
  by_contra b
  exact e (by rw [dropSecond,if_neg b])

omit [Countable α] in
include rate in
lemma rebate :
    Change v (dropSecond tag v) D (σ+ρ) 1 := by
  refine ⟨zero_le_one,rate,fun a h => ⟨?_,rate a⟩⟩
  unfold dropSecond at *
  split <;> simp_all

#print axioms killed
#print axioms bridge
#print axioms rebate

end YMCS.Curvature.Jet
