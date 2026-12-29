import MassSecant
set_option autoImplicit false
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Torus.Bridge.Chart
open Strip Plane Vacuum.Forest.Coupling Vacuum.Comparison
open YMCS.StripPrice.Cut
noncomputable section
variable {β : ℝ} {r j a b s : ℕ} {N : Shape}

open Vacuum.Forest Real
variable {D H : Shape} {z : Shape → ℝ}

def sandwich (z : Shape → ℝ) (D H N : Shape) :=
  count N / count D * (log (z D)-7*(2*log (z H)-log (z D))) ≤ log (z N) ∧
  log (z N) ≤ count N / count D * log (z D)

lemma readable_sandwich (h : Readable z) (f : Full (r+1) D) (d : Half (r+1) H)
    (t : Tall (2*(r+1)) N) : sandwich z D H N := by
  obtain ⟨W,e⟩ := h r
  have g := grid_sandwich W (units_hi (t 2)) (units_hi (t 0)) (units_hi (t 1))
    (units_mesh (t 2)) (units_mesh (t 0)) (units_mesh (t 1))
  have a : dim (2*(r+1)) (r+1) (2*(r+1)) = H := by
    funext i
    apply PNat.eq
    rw [d]
    fin_cases i
    · exact max_eq_right (by omega : 1 ≤ r+1)
    · exact max_eq_right (by omega : 1 ≤ 2*(r+1))
    · exact max_eq_right (by omega : 1 ≤ 2*(r+1))
  have b : dim (N 2).val (N 0).val (N 1).val = N := by
    funext i
    apply PNat.eq
    fin_cases i
    · exact max_eq_right (N 0).pos
    · exact max_eq_right (N 1).pos
    · exact max_eq_right (N 2).pos
  unfold Boxes.surplus at g
  rw [W.swap 1 2 2 W.grid.one W.grid.two W.grid.two] at g
  simp only [e,ticks_one,ticks_two,ticks_units,a,b,← full_shape f] at g
  unfold sandwich
  rwa [ratio_three f]

theorem heat_sandwich (h : HeatLimit z) (f : Full (r+1) D) (d : Half (r+1) H)
    (t : Tall (2*(r+1)) N) : sandwich z D H N := by
  obtain ⟨p,w,u,v⟩ := h
  have m (M : Shape) := (v M).log (p M).ne'
  have g (j : ℕ) := readable_sandwich (u j) f d t
  refine ⟨le_of_tendsto_of_tendsto ?_ (m N) (Eventually.of_forall fun j => (g j).1),
    le_of_tendsto_of_tendsto (m N) ?_ (Eventually.of_forall fun j => (g j).2)⟩
  · exact tendsto_const_nhds.mul ((m D).sub (tendsto_const_nhds.mul
      ((tendsto_const_nhds.mul (m H)).sub (m D))))
  · exact tendsto_const_nhds.mul (m D)

end
end YMCS.Torus.Bridge.Chart
