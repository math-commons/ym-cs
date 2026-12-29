import CutLengthSamples
/-!
# Contraction by one half for every normalized higher cumulant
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

lemma cut (n m j : ℕ) :
    unitBox n m (j+1) 1 = unitBox (stretch n) m j 2 := by
  funext i
  apply Subtype.ext
  have e (n : ℕ) : 1 ≤ CapSignal.width n := by unfold CapSignal.width; omega
  fin_cases i <;>
    simp [unitBox,FiveBox.Schedule.lattice,FiveBox.Schedule.mesh,FiveBox.Schedule.side,CapSignal.panel,regularGrid,
      max_eq_right (e _),FiveBox.Schedule.count,pow_succ] <;>
    (try unfold CapSignal.width stretch) <;> ring

lemma rate (a : 2 ≤ d) : ‖2/(2:ℂ)^d‖ ≤ 1/2 := by
  rw [norm_div,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num]
  have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) a
  rw [div_le_iff₀ (by positivity : (0:ℝ)<2^d)]
  linarith only [e]

theorem halves (a : 2 ≤ d) (u : 1 ≤ B) (l n m : ℕ) (p : Prices 1 D) (e : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) B,
      ‖indexAt (unitBox n m j 2) l (base j*x) (Mirror.fee l D) d‖ <
        1/2 * ‖indexAt (unitBox n m j 1) l (base j*x) (Mirror.fee l D) d‖ + δ := by
  have q := Metric.tendsto_nhds.mp ((widened u l n m p).limit d) δ e
  simp only [dist_zero_right] at q
  filter_upwards [eventually_prod_principal_iff.mp q,preparation n m 1 u,
    preparation n m 2 u] with j w g h x v
  have f := w x v
  change ‖Micro.coef (Micro.change l n m j x) (span (Mirror.fee l D) n m j x) d‖ < δ at f
  rw [pair_index l (g _ v) (h _ v) p d,norm_sub_rev] at f
  have y := (norm_sub_norm_le _ _).trans_lt f
  rw [norm_mul] at y
  linarith only [y,mul_le_mul_of_nonneg_right (rate a)
    (norm_nonneg (indexAt (unitBox n m j 1) l (base j*x) (Mirror.fee l D) d))]

#print axioms cut
#print axioms rate
#print axioms halves

end Halving

end YMCS.Marked.FiniteLevel.Flow
