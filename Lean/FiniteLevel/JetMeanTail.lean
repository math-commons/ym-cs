import JetPairSeries
import LoopMarkedJet
import TaylorMean

/-!
# Inherited one-body corrections

An already connected insertion enters the next step linearly.
This estimate retains its full Taylor dependence on the background.
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Marked.Rows MeasureTheory
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Occurrence YMCS.AbsoluteSeries YMCS.Evaluation
open YMCS.TagMoment
variable {n : ℕ} {ι α Y : Type} [LinearOrder ι] [Fintype ι] [Countable α]
    (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (j : Fin n ↪ ι) (tag : α → Option (Fin n)) (v : α → ℂ)
    (s : Spare P) (row : Row V (twice P s))
    (hit : Support V j tag)
variable {J : Type} (a : α → J →₀ ℕ)
    [PseudoMetricSpace Y] [Finite Y] [DecidableEq Y] [DecidableEq α]
    {D : α → ℝ} {σ : ℝ} {p : ι → Y} {L : α → Finset Y} {b : J → Y}


open YMCS.LocalRoot YMCS.RootError YMCS.TagStep

def meanLow (i : Fin n) (N : ℕ) (u : J → ℂ) :=
  ∑' m, if highOrder V m < N then
    power u (Background.total a m) * LocalTag.series V (twice P s) j tag volume i v m else 0

include row hit in
theorem mean_tail (i : Fin n) (N : ℕ) (hs : 0 ≤ σ)
    (nn : ∀ z, 0 ≤ D z) (inc : ∀ z, ∀ k ∈ V.S z, p k ∈ L z)
    (diam : ∀ z, ∀ y ∈ L z, ∀ w ∈ L z, dist y w ≤ D z)
    (rate : ∀ z, ‖v z‖ * Real.exp (σ * D z) ≤ 1)
    (low : ∀ z, ∀ k ∈ (a z).support, b k ∈ L z) :
    ∃ X : A (J →₀ ℕ), SpatialCost.cost ((SpatialCost.actual p b hs).edge (j i) (j i)) X ≤
      (coefficient N / P.δ * P.t)^N ∧
      ∀ u : J → ℂ, ∀ hu : ∀ k, ‖u k‖ ≤ 1,
        LocalTag.moment V (twice P s) tag volume i (TaylorLog.decorate a u v) =
          meanLow V P j tag v s a i N u + test (character u hu) X := by
  have hx := (at_tag j {i} i).mpr (mem_singleton_self _)
  have H : Change v (fun _ => 0) D (σ+0) 1 :=
    ⟨zero_le_one,by simpa,fun z _ => ⟨rfl,by simpa using rate z⟩⟩
  have G : Geometry V.S p L (j i) v (fun _ => 0) D 0 :=
    ⟨nn,inc,diam,fun z _ => Or.inl (nn z)⟩
  let r := fun m => if N ≤ highOrder V m then LocalTag.series V (twice P s) j tag volume i v m else 0
  let price := fun m => ‖r m‖ * Real.exp (σ * spread p L (j i) m)
  let core := fun m => ‖jet V P s volume (active j {i}) (j i) m‖
  have h : Summable (fun m => if N ≤ highOrder V m then core m else 0) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
      (basic_cost V P s volume Slice.triple_dim row hx).1
    · split <;> first | exact norm_nonneg _ | exact le_rfl
    · split <;> first | exact le_rfl | exact norm_nonneg _
  have q (m) : price m ≤ if N ≤ highOrder V m then core m else 0 := by
    dsimp only [price,r,core]
    split
    · rw [WilsonLoop.Marked.High.jet_eq V P s volume Slice.triple_dim row hx]
      simpa only [LocalTag.zero, sub_zero,zero_mul,neg_zero,Real.exp_zero,one_mul] using
        LocalTag.term V (twice P s) j tag volume Slice.triple_dim row (still_open _ s) i G H hs le_rfl m
    · simp
  have a₁ : Summable price := Summable.of_nonneg_of_le
    (fun m => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) q h
  obtain ⟨X,priceX,key⟩ := Background.group a low p (j i) hs r a₁.hasSum
  refine ⟨X,priceX.trans ((a₁.tsum_le_tsum q h).trans
    ((polynomial_tail V P s volume Slice.triple_dim row hx N).trans ?_)),?_⟩
  · exact pow_le_pow_left₀ (mul_pos (radiusCost_pos P N) P.tp).le
      (mul_le_mul_of_nonneg_right (fixed_width P s N) P.tp.le) _
  intro u hu
  have f := (RootError.disk H (add_nonneg hs le_rfl) nn).1
  have h' : ∀ z, ‖TaylorLog.decorate a u v z‖ ≤ 1 := fun z =>
    (norm_mul_le _ _).trans (mul_le_one₀ ((character u hu).le _) (norm_nonneg _) (f z))
  have y := LinearTag.first V (twice P s) j tag (TaylorLog.decorate a u v) volume Slice.triple_dim
    row (still_open _ s) hit h' i
  apply sub_eq_iff_eq_add.mp
  symm
  unfold meanLow
  apply HasSum.tsum_eq
  refine (y.sub (key u hu)).congr_fun ?_
  intro m
  change _ = LocalTag.series V (twice P s) j tag volume i (TaylorLog.decorate a u v) m - _
  rw [decorated_term V (twice P s) j tag v a i u hu]
  by_cases l : highOrder V m < N
  · simp [r,l,not_le_of_gt l]
  · simp [r,l,not_lt.mp l]

#print axioms mean_tail
end YMCS.Curvature.Jet
end
