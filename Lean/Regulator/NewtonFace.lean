import NewtonExtension
import UnitArea
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}
variable {X Y H : ℝ}
variable {U : Family}

open Bridge.Chart ObservationGrid
open Vacuum.Slice.Continuation (inputGrid)
open Vacuum.Slice.Continuation.Combined.Axial RegularCover
variable {l : ℕ+} {K : ℤ} {X₀ Y₀ Z : ℕ} {M : Shape}

lemma dim_floor (a : 0 < R) (b : 0 < F) (v : bandIndex R X F i) (w : bandIndex R Y F j)
    (u : bandIndex R L F m) : SideFloor R F (dim m i j) := by
  have l (x : ℕ) (p : R*F ≤ x) (q : 0 < x) : R*F ≤ (Bridge.Chart.length x).val := by
    rwa [length_val q]
  intro t
  fin_cases t
  · exact l _ v.1 (v.pos a b)
  · exact l _ w.1 (w.pos a b)
  · exact l _ u.1 (u.pos a b)

lemma dim_price (a : 0 < R) (b : 0 < F) (v : bandIndex R X F i) (w : bandIndex R Y F j)
    (u : bandIndex R L F m) : area (dim m i j)/F^2 ≤ X*Y+Y*L+X*L := by
  have h := v.pos a b
  have s := w.pos a b
  have q := u.pos a b
  have e : area (dim m i j) = (i:ℝ)*j + (j:ℝ)*m + (i:ℝ)*m := by
    rw [area,count_three,reciprocal]
    change ((Bridge.Chart.length m).val:ℝ)*(Bridge.Chart.length i).val*
      (Bridge.Chart.length j).val*(1/(Bridge.Chart.length m).val+1/(Bridge.Chart.length i).val+
        1/(Bridge.Chart.length j).val) = _
    rw [length_val h,length_val s,length_val q]
    field_simp
  have t := mul_le_mul v.2 w.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans v.2)
  have y := mul_le_mul w.2 u.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans w.2)
  have z := mul_le_mul v.2 u.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans v.2)
  rw [e,div_le_iff₀ (by positivity)]
  linarith only [t,y,z]

end
end YMCS.Torus.ShortTrace
