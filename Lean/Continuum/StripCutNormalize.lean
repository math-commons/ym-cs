import StripCutDouble
/-! Normalize propagation and the strip operator by the top heat weight. The total thermal trace retains its multiplicity. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
variable {P : ℕ → MatrixEntries} {Q : MatrixEntries} {A : ℕ → ℕ → MatrixEntries} {D : ℕ → ℝ}

def normalized (X : ℕ → ℝ) (Q : MatrixEntries) (t a b : ℝ) :=
  double X Q a b / (X 0 ^ a * X 0 ^ b) / (traceAt X t / X 0 ^ t)

def reduce (X : ℕ → ℝ) (Q : MatrixEntries) : MatrixEntries :=
  fun i => if 0 < X i.1 ∧ 0 < X i.2 then Q i else 0

lemma reduced_column (w : Bounded Q C) (X : ℕ → ℝ) : Bounded (reduce X Q) C := by
  have q (i j : ℕ) : ‖reduce X Q (j,i)‖^2 ≤ ‖Q (j,i)‖^2 := by
    rw [reduce]
    split
    · exact le_rfl
    · simp
  have v : Columns (reduce X Q) :=
    fun i => Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun j => q i j) (w.1 i)
  exact ⟨v,fun i => ((v i).tsum_le_tsum (q i) (w.1 i)).trans (w.2 i)⟩

lemma thermal_live (d : HeatList f X) (q : 0 < X j) (μ t : ℝ) :
    thermal X t j = exp (-t*shifted X μ j) := by
  rw [shifted,if_pos q,mul_sub,exp_sub,heat_term q,heat_term d.top]; rfl

lemma relative_terms (d : HeatList f X) (Q : MatrixEntries) (μ : ℝ)
    (p : 0 < a) (q : 0 < b) (l : t-2*h-b = a) (i : ℕ × ℕ) :
    pairTerms (reduce X Q) X μ h t b i =
    thermal X a i.1 * thermal X b i.2 * ‖Q (i.2,i.1)‖^2 / mass (thermal X t) := by
  simp only [pairTerms,term,entry,amplitude,prob,reduce]
  rcases (d.1 i.1).eq_or_lt with e|u
  · simp [thermal,← e,Real.zero_rpow p.ne']
  rcases (d.1 i.2).eq_or_lt with e|v
  · simp [thermal,← e,Real.zero_rpow q.ne']
  rw [if_pos ⟨v,u⟩,thermal_live d u μ,thermal_live d u μ,thermal_live d v μ]
  have r (x y : ℝ) : exp (-t*x) * exp (2*h*x) * exp (-b*(y-x)) =
      exp (-a*x) * exp (-b*y) := by
    rw [← exp_add,← exp_add,← exp_add,← l]
    congr 1
    ring
  linear_combination (‖Q (i.2,i.1)‖^2 / mass (thermal X t)) *
    r (shifted X μ i.1) (shifted X μ i.2)

lemma mass_relative (X : ℕ → ℝ) (t : ℝ) :
    mass (thermal X t) = traceAt X t / X 0 ^ t := by
  unfold mass thermal traceAt power
  rw [tsum_div_const]

theorem normalized_eq (d : HeatList f X) (Q : MatrixEntries) (μ : ℝ)
    (p : 0 < a) (q : 0 < b) (l : t-2*h-b = a) :
    normalized X Q t a b = ∑' i, pairTerms (reduce X Q) X μ h t b i := by
  simp_rw [relative_terms d Q μ p q l]
  rw [mass_relative,tsum_div_const,normalized,double,← tsum_div_const]
  congr 1
  apply tsum_congr
  intro i
  rw [pair,thermal,thermal]
  ring

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
