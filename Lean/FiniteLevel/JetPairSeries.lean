import JetPairTail
import LocalJetTaylor
/-!
# Separating the actual low orders from the spatially anchored remainder
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Marked.Rows MeasureTheory
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Occurrence YMCS.AbsoluteSeries YMCS.Evaluation
open YMCS.TagMoment
variable {ι α Y : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (j : Fin 2 ↪ ι) (tag : α → Option (Fin 2)) (v : α → ℂ)
    (s : Spare P) (row : Row V (twice P s))
    (hit : Support V j tag)
variable {J : Type} (a : α → J →₀ ℕ)
    [PseudoMetricSpace Y] [Finite Y] [DecidableEq Y] [DecidableEq α]
    {D : α → ℝ} {σ ρ : ℝ} {p : ι → Y} {L : α → Finset Y} {b : J → Y}


/-- Keep precisely the terms strictly below order N. The background
series in each such order is not truncated. -/
def pairLow (N : ℕ) (u : J → ℂ) :=
  ∑' m, if highOrder V m < N then
    power u (Background.total a m) * selection V P j tag v s volume m else 0

def coefficient (N : ℕ) := 8192 * WordBound.loss N

lemma coefficient_pos (N : ℕ) : 0 < coefficient N :=
  mul_pos (by norm_num) (zero_lt_one.trans_le (WordBound.loss_one N))

theorem fixed_width (P : Parameters) (s : Spare P) (N : ℕ) :
    radiusCost P N ≤ coefficient N / P.δ := by
  have r := P.rp
  have δ := P.tp.trans_le P.td
  have h : 24 * (P.C*P.δ) ≤ P.r := by
    have t := s.ball
    field_simp at t
    linarith
  have p := mul_le_mul_of_nonneg_left h (zero_le_one.trans (WordBound.loss_one N))
  unfold radiusCost coefficient
  field_simp
  linarith

include row hit in
theorem taylor_remainder (N : ℕ) (hs : 0 ≤ σ) (hr : 0 ≤ ρ)
    (nn : ∀ z, 0 ≤ D z) (inc : ∀ z, ∀ k ∈ V.S z, p k ∈ L z)
    (diam : ∀ z, ∀ y ∈ L z, ∀ w ∈ L z, dist y w ≤ D z)
    (rate : ∀ z, ‖v z‖ * Real.exp ((σ+ρ) * D z) ≤ 1)
    (low : ∀ z, ∀ k ∈ (a z).support, b k ∈ L z) :
    ∃ X : A (J →₀ ℕ), SpatialCost.cost ((SpatialCost.actual p b hs).edge (j 0) (j 0)) X ≤
      Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) * (coefficient N / P.δ * P.t)^N ∧
      ∀ u : J → ℂ, ∀ hu : ∀ k, ‖u k‖ ≤ 1, pairMoment V P tag v s a u =
        pairLow V P j tag v s a N u + test (character u hu) X := by
  obtain ⟨g,w⟩ := pair_tail V P j tag v s volume Slice.triple_dim row hit nn inc diam rate hs hr N
  let r := fun m => if N ≤ highOrder V m then selection V P j tag v s volume m else 0
  have e : HasSum (fun m => ‖r m‖ * Real.exp (σ * LocalRoot.spread p L (j 0) m)) _ :=
    g.hasSum.congr_fun (g:=fun m => ‖r m‖ * Real.exp (σ * LocalRoot.spread p L (j 0) m))
      (fun m => by dsimp only [r,localCost]; split <;> simp)
  obtain ⟨X,price,key⟩ := Background.group a low p (j 0) hs r e
  refine ⟨X,price.trans (w.trans ?_),?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos (radiusCost_pos P N) P.tp).le
      (mul_le_mul_of_nonneg_right (fixed_width P s N) P.tp.le) _) (Real.exp_pos _).le
  intro u hu
  have f := (RootError.disk (TagStep.from_unit V v rate ∅) (add_nonneg hs hr) nn).1
  have h : ∀ z, ‖TaylorLog.decorate a u v z‖ ≤ 1 := fun z =>
    (norm_mul_le _ _).trans (mul_le_one₀ ((character u hu).le _) (norm_nonneg _) (f z))
  have y := actual_pair V P j tag (TaylorLog.decorate a u v) s volume Slice.triple_dim row h hit
  apply sub_eq_iff_eq_add.mp
  symm
  unfold pairLow
  apply HasSum.tsum_eq
  refine (y.sub (key u hu)).congr_fun ?_
  intro m
  rw [decorated V P j tag v s a u hu]
  by_cases l : highOrder V m < N
  · simp [r,l,not_le_of_gt l]
  · simp [r,l,not_lt.mp l]

#print axioms fixed_width
#print axioms taylor_remainder
end YMCS.Curvature.Jet
end
