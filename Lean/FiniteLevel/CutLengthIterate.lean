import CutLengthContraction
/-!
# Arbitrarily many fixed physical time cuts before the continuum limit
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb
namespace Halving
variable {B t : ℝ} {z : ℂ} {d : ℕ}

lemma drop_first {Q : ℕ → Prop} (e : ∀ᶠ j in atTop, Q (j+1)) :
    ∀ᶠ j in atTop, Q j := by
  obtain ⟨J,h⟩ := eventually_atTop.mp e
  filter_upwards [eventually_ge_atTop (J+1)] with j u
  rw [show j = j-1+1 by omega]
  exact h _ (by omega)

theorem iterate (a : 2 ≤ d) (l m : ℕ) (p : Prices 1 D) (e : 0 < δ) (h n : ℕ) (u : 1 ≤ B) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) B,
      ‖indexAt (unitBox n m j 1) l (base j*x) (Mirror.fee l D) d‖ ≤ 2 * (1/2:ℝ)^h + δ := by
  induction h generalizing n B with
  | zero =>
    filter_upwards [preparation n m 1 u] with j g x t
    rw [pow_zero,mul_one]
    exact ((regular (g x t) p l).cost d).trans (le_add_of_nonneg_right e.le)
  | succ h ih =>
    have r : 1 ≤ 2*B := by linarith
    apply drop_first
    filter_upwards [ih (stretch n) r,halves a r l (stretch n) m p (half_pos e)] with j g s x t
    have f : 2*x ∈ Set.Icc (1:ℝ) (2*B) := ⟨by linarith [t.1],by linarith [t.2]⟩
    rw [cut,show base (j+1)*x = base j*(2*x) by unfold base; rw [pow_succ]; ring,pow_succ]
    linarith only [g _ f,s _ f]

theorem single (a : 2 ≤ d) (l n m : ℕ) (p : Prices 1 D) (u : 1 ≤ B) (e : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) B,
      ‖indexAt (unitBox n m j 1) l (base j*x) (Mirror.fee l D) d‖ < δ := by
  have q := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  obtain ⟨h,v⟩ := (q.eventually_lt_const (show 0 < δ/4 by positivity)).exists
  filter_upwards [iterate a l m p (half_pos e) h n u] with j t x y
  linarith only [t x y,v]

#print axioms drop_first
#print axioms iterate
#print axioms single

end Halving

end YMCS.Marked.FiniteLevel.Flow
