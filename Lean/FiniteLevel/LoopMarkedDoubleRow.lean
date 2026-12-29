import LoopMarkedDoubleCost

/-!
# Sharp simultaneous variation of a target and an inherited background
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Occurrence
variable {ι α β γ : Type} [LinearOrder ι]
    (V : Input ι α Colour.Triple ℂ) (W : Input ι β Colour.Triple ℂ)
    (U : Input ι γ Colour.Triple ℂ) (P : Parameters)
variable {J Y : Type} [PseudoMetricSpace Y] {p : ι → Y} {q : J → Y} {σ : ℝ}
variable {V W U}
variable (A : Ribbon V p q σ) (B : Ribbon W p q σ) (C : Ribbon U p q σ)
variable [Fintype ι] [Countable α] [Countable β] [Countable γ]
    (s : Spare P) (rv : Row V P) (rw : Distributed W P) (ru : Target U P)


variable (R : β → Prop) (S : γ → Prop) (y k u : ℂ)
    (hy : ‖y‖ ≤ 1) (hk : ‖k‖ ≤ 1) (hu : ‖u‖ ≤ 1)

include rv rw ru s hy in
theorem double_gain [LinearOrder (ι ⊕ Fin 1)] (hσ : 0 ≤ σ)
    (x : J → ℂ) (hx : ∀ j, ‖x j‖ ≤ 1) :
    gain (augmented V W U) (twice P s) (right 0) (sum3 A.low B.low C.low)
      (secondFlag R) y (double A B C R S 1 k 0) (double A B C R S 1 0 0) x =
        twoLog P A B C s R S y k 0 x := by
  rw [gain,double_join,double_join]
  exact sub_eq_self.mpr (empty_log P A B C s rv rw ru R S y hy hσ x hx)

include rv rw ru s hy hk hu in
theorem double_row [Finite Y] (hσ : 0 ≤ σ) (o : Y) (t : ∀ a, o ∈ C.L a) :
    ∃ T : AbsoluteSeries.A (J →₀ ℕ), cost (anchor q hσ o) T ≤
        (‖u‖+‖y‖*‖k‖)*(1048576*P.t/P.δ)^2 ∧
      ∀ x : J → ℂ, ∀ hx : ∀ j, ‖x j‖ ≤ 1, ∃ b d : ℂ,
        LogRead (P.δ/P.t) (ground P A B R y x) (payload P C S k u x) 1 b ∧
        LogRead (P.δ/P.t) (ground P A B R 0 x) (payload P C S k 0 x) 1 d ∧
        Evaluation.test (character x hx) T = b-d := by
  letI : LinearOrder (ι ⊕ Fin 1) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  have a := augmented_row V W U P s rv rw ru
  have r := still_open P s
  obtain ⟨T,b,f⟩ := gap_price (augmented V W U) (twice P s) (right 0)
    (sum3 A.low B.low C.low) a r hσ (anchored A B C o t _ _)
    (extra_target A B C R S y k u hy hk hu) (external_inside A B C)
  obtain ⟨D,e,g⟩ := extra_price (augmented V W U) (twice P s) (right 0)
    (sum3 A.low B.low C.low) a r (secondFlag R) y hσ (anchored A B C o t _ _)
    (ordinary_target A B C R S 1 k (by simp) hk) (external_inside A B C) hy
  refine ⟨T+D,?_,?_⟩
  · refine (addCost _ _ _).trans ((add_le_add b e).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_left (uniform_disk _ s) (by positivity)
  intro x hx
  refine ⟨_,_,double_read P A B C s rv rw ru R S y k u hy hk hu hσ x hx,
    double_read P A B C s rv rw ru R S 0 k 0 (by simp) hk (by simp) hσ x hx,?_⟩
  rw [map_add,f x hx,g x hx,double_gain P A B C s rv rw ru R S y k hy hσ x hx,
    double_gain P A B C s rv rw ru R S 0 k (by simp) hσ x hx]
  unfold twoLog
  abel

#print axioms double_gain
#print axioms double_row
end YMCS.Torus.WilsonLoop.Marked
