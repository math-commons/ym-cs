import UnitSingle
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

lemma unit_absorb (u : 0 < σ) (T₀ : ℝ) : ∃ T₁ : ℝ, ∀ T ≥ T₁,
    ∀ F, F ≤ exp (σ*T/4) →
    (∀ k, ⌊T⌋₊ ≤ k → InRange σ T₀ F k) ∧
    unitCharge σ ⌊T⌋₊ ≤ exp (-(σ*T/8)) ∧ 0 ≤ T := by
  obtain ⟨m,y⟩ := eventually_atTop.mp (shifts_small u)
  have f := polynomial (show 0 < σ/8 by positivity) (1+(1-ratioUnit σ)⁻¹) 0
  obtain ⟨B,b⟩ := eventually_atTop.mp f
  refine ⟨max (max (max B 2) (2*m)) (2*T₀),?_⟩
  intro T h F v
  simp only [max_le_iff] at h
  obtain ⟨⟨⟨l,e⟩,a⟩,z⟩ := h
  have o : T/2 ≤ (⌊T⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one T,e]
  refine ⟨?_,?_,by linarith⟩
  · intro j q
    have r : T/2 ≤ (j:ℝ) := o.trans (by exact_mod_cast q)
    have i : m ≤ j := by exact_mod_cast (show (m:ℝ) ≤ j by linarith)
    refine ⟨by linarith,v.trans (exp_le_exp.mpr ?_),y _ i⟩
    linarith only [mul_le_mul_of_nonneg_left r u.le]
  · have k := b T l
    rw [pow_zero,mul_one] at k
    rw [unitCharge,ratioUnit_power]
    apply (mul_le_mul_of_nonneg_left k (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left o u.le]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
