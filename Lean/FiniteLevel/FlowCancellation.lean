import FlowOscillation
/-!
# Unconditional site-energy cancellation on the actual signed regulator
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

theorem cancellation (l n m : ℕ) (e : 0 < δ) :
    ∀ᶠ j in atTop, ∀ x ∈ Set.Icc (1:ℝ) 2, |localScale l n m j x| < δ := by
  obtain ⟨D,p⟩ := prices (by norm_num : (0:ℝ)<1)
  let r := δ / bound l D
  have a : 0 < r := div_pos e (bound_pos _ _)
  have z : Tendsto (fun j => r / size n m j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (size_top n m)
  filter_upwards [oscillation l n m r (mul_pos e a),sizing n m 1,sizing n m 2,
    z.eventually_lt_const (show (0:ℝ)<1/2 by norm_num)] with j t u v f x h
  obtain ⟨y,b,w,g⟩ := tiny u v p h l a f.le
  have q := t x h y b w.le
  have B : bound l D * r ^ 2 = δ * r := by
    rw [sq,← mul_assoc,show bound l D * r = δ from mul_div_cancel₀ δ (bound_pos l D).ne']
  rw [B] at g
  exact lt_of_mul_lt_mul_right (by linarith only [q,g] :
    |localScale l n m j x| * r < δ * r) a.le

theorem uniform (l n m : ℕ) (e : 0 < δ) :
    ∀ᶠ j in atTop, ∀ β, PeriodBand j β → |β * delta l n m j β| < δ := by
  filter_upwards [cancellation l n m (half_pos e)] with j y β h
  have v : β / base j ∈ Set.Icc (1:ℝ) 2 :=
    ⟨(one_le_div (base_pos j)).mpr h.1,(div_le_iff₀ (base_pos j)).mpr h.2⟩
  have g := y _ v
  have p := h.pos
  have q := base_pos j
  rw [localScale,mul_div_cancel₀ _ q.ne',abs_mul,abs_of_pos q] at g
  rw [abs_mul,abs_of_pos p]
  exact (mul_le_mul_of_nonneg_right h.2 (abs_nonneg _)).trans_lt (by linarith only [g])

theorem intensive (l n m : ℕ) (e : 0 < δ) :
    ∀ᶠ j in atTop, ∀ β, PeriodBand j β → |scaleCost l n m j β| < δ * size n m j := by
  filter_upwards [uniform l n m (half_pos e)] with j t β h
  have a : scaleCost l n m j β = 2 * size n m j * (β * delta l n m j β) := mul_assoc _ _ _
  rw [a,abs_mul,abs_of_pos (mul_pos two_pos (size_pos _ _ _))]
  exact (mul_lt_mul_of_pos_left (t β h) (mul_pos two_pos (size_pos _ _ _))).trans_eq (by ring)

#print axioms cancellation
#print axioms uniform
#print axioms intensive

end YMCS.Marked.FiniteLevel.Flow
