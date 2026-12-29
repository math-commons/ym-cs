import MicroWitness
/-!
# All-order cancellation and a uniform complex neighborhood of each real band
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
namespace Micro
variable {z : ℂ} {f : ℂ → ℂ} {R t : ℝ}

theorem coefficients (l n m d : ℕ) (p : Prices 1 D) (u : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) 2,
      ‖coef (change l n m j x) (reach (Mirror.fee l D) n m j) d‖ < δ := by
  have e := Metric.tendsto_nhds.mp ((vanishing l n m p).limit d) δ u
  simp only [dist_zero_right] at e
  exact eventually_prod_principal_iff.mp e

theorem all_orders (l n m d : ℕ) (u : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) 2,
      (base j / size n m j)^d * ‖iteratedDeriv d (change l n m j x) 0‖ < δ := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  let c := Mirror.fee l D
  have g := unit_pos c
  have a : 0 < (d.factorial:ℝ) := by positivity
  filter_upwards [coefficients l n m d p (div_pos (mul_pos (pow_pos g d) u) a)] with j v x h
  have q := v x h
  rw [coef,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (reach_pos _ _ _ _),Complex.norm_natCast,div_lt_div_iff_of_pos_right a] at q
  rw [show reach (Mirror.fee l D) n m j = unit c * (base j/size n m j) by
    unfold reach c; ring,mul_pow,mul_assoc] at q
  exact (mul_lt_mul_iff_right₀ (pow_pos g _)).mp q

theorem tube (l n m : ℕ) (p : Prices 1 D) (a : 0 ≤ t) (b : t < 1) (u : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) 2, ∀ z : ℂ, ‖z‖ ≤ reach (Mirror.fee l D) n m j * t →
      ‖change l n m j x z‖ < δ :=
  eventually_prod_principal_iff.mp ((vanishing l n m p).interior a b u)

#print axioms coefficients
#print axioms all_orders
#print axioms tube

end Micro

end YMCS.Marked.FiniteLevel.Flow
