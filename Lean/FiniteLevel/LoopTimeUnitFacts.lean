import LoopTimeUnitWindow
/-!
# Uniform finite-lattice positivity and the vanishing negative-energy allowance
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Grid
variable {I : Type} {G : Grid I} {f : Filter I} {u v w : Tape ℝ}
variable {p q : I → ℝ → ℤ} {z r : I → ℤ} {t : ℝ}
variable {l : ℕ} {S : Data}

open scoped NNReal InnerProductSpace
open UnitTime

structure Estimates (n : ℕ) (Q D R : ℝ) : Prop where
  size : 0 ≤ Q ∧ Q ≤ 4
  gradient : 0 ≤ R ∧ R ≤ 16
  bound : |D| ≤ 8
  cauchy : D^2 ≤ Q * R
  lower : -4 ≤ (n:ℝ) * D

theorem raw_facts (a : EvenBox N) {β : ℝ} (b : 1 ≤ β) (l : ℕ) (C : ℕ → Spatial N)
    {w : Tape ℤ} {u n : ℕ} (h : UnitTime.Space N w u n) :
    let K := UnitTime.channel β l C w
    Estimates n (gram u K 0).re (UnitTime.energy u K).re (gradientPair u K 0).re := by
  let K := UnitTime.channel β l C w
  have z : ∀ d, ‖K d‖ ≤ 1 := fun _ => pair_le _ _ _ a _ _
  have p := UnitTime.cauchy l C a b h.front_first h.front_next
  refine ⟨⟨(Complex.nonneg_iff.mp (reflection_norm _ _ _ _ _ a b h.front_first)).1,?_⟩,
    ⟨(Complex.nonneg_iff.mp (gradient_norm _ _ _ _ a b h.front_response)).1,?_⟩,
    ?_,?_,finite_floor l C a b h⟩
  · exact (Complex.re_le_norm _).trans ((gram_bound K u zero_le_one z 0).trans_eq (by norm_num))
  · exact (Complex.re_le_norm _).trans ((gradient_bound K u z 0).trans_eq (by norm_num))
  · exact (Complex.abs_re_le_norm _).trans ((energy_bound K u zero_le_one z).trans_eq
      (by norm_num))
  · rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _).trans p

theorem Grows.estimates (d : G.Grows f) (l : ℕ) (v : TestWord) (n : ℕ) :
    ∀ᶠ j in f, Estimates n (G.sizeAt (G.rowsAt l) v j) (G.energyAt (G.rowsAt l) v j)
      (G.slopeAt (G.rowsAt l) v (fun _ => 0) j) := by
  filter_upwards [d.even,d.thermal,d.openAt d.unit_ticks v (2*n+4)] with j a b h
  exact raw_facts a b l (G.loops j) h

end Grid

#print axioms Grid.raw_facts
#print axioms Grid.Grows.estimates

end YMCS.Torus.WilsonLoop.Time
