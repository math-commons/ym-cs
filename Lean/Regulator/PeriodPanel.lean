import MassGrid
import PeriodThree
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.Bridge.Chart
noncomputable section
open Vacuum.Forest Vacuum.Forest.Coupling
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {M N D H : Shape} {r n : ℕ} {δ : ℝ} {z : Shape → ℝ}

def Between (n : ℕ) (δ : ℝ) (M N : Shape) :=
  ∀ i, 2*n ≤ (M i).val ∧ (M i).val ≤ (N i).val ∧
    ((N i).val:ℝ) ≤ (1+δ)*(M i).val

lemma Between.strip (s : Between (r+1) δ M N) (i : Axis) :
    Interval (units r (M i).val) (units r (N i).val) δ := by
  obtain ⟨x,y,v⟩ := s i
  refine ⟨units_hi x,?_,?_⟩
  · unfold units
    exact div_le_div_of_nonneg_right (by exact_mod_cast y) (by positivity)
  rw [units,units,← mul_div_assoc]
  exact div_le_div_of_nonneg_right v (by positivity)

def unitP (n : ℕ) (z : Shape → ℝ) (M : Shape) := (n:ℝ)^3 * (log (z M)/count M)

lemma readP (W : Boxes (r+1)) (g : ∀ x y t, W.Z x y t =
    z (dim (ticks r x) (ticks r y) (ticks r t))) (M : Shape) :
    W.grid.pressure (units r (M 2).val) (units r (M 0).val) (units r (M 1).val) =
      unitP (r+1) z M := by
  have b : dim (M 2).val (M 0).val (M 1).val = M := by
    funext i
    apply PNat.eq
    fin_cases i
    · exact max_eq_right (M 0).pos
    · exact max_eq_right (M 1).pos
    · exact max_eq_right (M 2).pos
  change W.P _ _ _ = _
  rw [Boxes.P,g,ticks_units,ticks_units,ticks_units,b,unitP,count_three]
  unfold units
  field_simp

lemma readSurplus (W : Boxes (r+1)) (g : ∀ x y t, W.Z x y t =
    z (dim (ticks r x) (ticks r y) (ticks r t))) (f : Full (r+1) D) (d : Half (r+1) H) :
    W.surplus = 2*log (z H)-log (z D) := by
  have a : dim (2*(r+1)) (r+1) (2*(r+1)) = H := by
    funext i
    apply PNat.eq
    rw [d]
    fin_cases i
    · exact max_eq_right (by omega : 1 ≤ r+1)
    · exact max_eq_right (by omega : 1 ≤ 2*(r+1))
    · exact max_eq_right (by omega : 1 ≤ 2*(r+1))
  unfold Boxes.surplus
  rw [W.swap 1 2 2 W.grid.one W.grid.two W.grid.two]
  simp only [g,ticks_one,ticks_two,a,← full_shape f]

end
end YMCS.Torus.Bridge.Chart
