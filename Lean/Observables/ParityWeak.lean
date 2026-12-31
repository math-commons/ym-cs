import ParityCap

/-!
# The parity signal on weak plaquettes, for every positive physical coupling

The side length, the integer m determining the separation and the requested
accuracy p can all be fixed independently before taking the mesh limit.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Matrix.Norms.L2Operator
namespace YMCS.Torus.ParityClover.Grid
open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap

variable {g L : ℝ} (m : ℕ+) (hL : 0 < L)

def box (j : ℕ) := (grid m j hL).sides
def coupling (g : ℝ) (j : ℕ) := beta g (grid m j hL).a

lemma even_box (j : ℕ) : EvenBox (box m hL j) := by
  have p : 4 ≤ count m j := by have h := large m j; unfold gap at h; omega
  have e : Even (count m j) := (even_two.mul_right 4).mul_right m.val |>.mul_right (gap j)
  obtain ⟨k,h⟩ := e
  intro i
  change ∃ n, count m j = endIndex n + 1
  exact ⟨k-2,by unfold endIndex; omega⟩

theorem refinement (hg : 0 < g) : Refinement (box m hL) (coupling m hL g) := by
  have small : Tendsto (fun j => (grid m j hL).a) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp (fine m hL)).fst_nhds
  have v : Tendsto (fun j => (grid m j hL).a * g) atTop (𝓝 0) := by
    simpa using small.mul_const g
  have w : ∀ j, 0 < (grid m j hL).a * g := fun j => mul_pos (grid m j hL).pos hg
  have u : Tendsto (fun j i => (grid m j hL).a * g *
      (((box m hL j) i).val:ℝ)) atTop (𝓝 (fun _ => L*g)) := by
    have h (j : ℕ) (i : Axis) :
        (grid m j hL).a * g * (((box m hL j) i).val:ℝ) = L*g := by
      change L / count m j * g * count m j = L*g
      rw [mul_right_comm, div_mul_cancel₀ _ (count_pos m j).ne']
    simp_rw [h]
    exact tendsto_const_nhds
  simpa only [beta, mul_one] using!
    bounded_volume v w (Eventually.of_forall (even_box m hL)) u

def inside (p : ℕ) (g : ℝ) (j : ℕ) :=
  let o := obs m j hL
  let f := coupling m hL g j
  distance L (fraction m)^5 *
    (weakPhase (radiusAt (p+2) f) f (o.node 0) (o.node 1) / scale g o)

def allowance (g L : ℝ) := 6 * 32768^2 * distance L (fraction m)^5 * (g/4)^6

theorem error_bound (hg : 0 < g) (p : ℕ) :
    ∀ᶠ j in atTop, |inside m hL p g j - scaled m j g hL| ≤
      allowance m g L / (coupling m hL g j)^(4*p+2) := by
  filter_upwards [weak_error (refinement m hL hg) p] with j h
  let o := obs m j hL
  let f := coupling m hL g j
  let d := distance L (fraction m)
  have hd : 0 < d := (geom m hL).distance_pos
  have ha := o.grid.pos
  have hb : 0 < f := beta_pos hg o
  have z := (strict_trace o.grid.sides hb.le 1).2
  have e : o.grid.a = 4/(f*g) := by
    change o.grid.a = 4 / (beta g o.grid.a * g)
    unfold beta
    field_simp
  let b := weakPhase (radiusAt (p+2) f) f (o.node 0) (o.node 1)
  change |d^5 * (b / scale g o) - d^5 * (numerator g o / scale g o)| ≤ _
  rw [← mul_sub, ← sub_div, abs_mul, abs_of_pos (pow_pos hd _), abs_div,
    abs_of_pos (scale_pos hg o)]
  have y : |b - numerator g o| ≤
      6 * 32768^2 / f^(4*p+8) * (Z o.grid.sides f 1).re := h (o.node 0) (o.node 1)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right y (scale_pos hg o).le)
    (pow_pos hd _).le).trans_eq ?_
  change d^5 * (6 * 32768^2 / f^(4*p+8) * (Z o.grid.sides f 1).re /
      ((Z o.grid.sides f 1).re * o.grid.a^6)) =
    6 * 32768^2 * d^5 * (g/4)^6 / f^(4*p+2)
  rw [e,show 4*p+8 = (4*p+2)+6 by omega, pow_add f (4*p+2)]
  field_simp

theorem inside_limit (hg : 0 < g) (p : ℕ) :
    Tendsto (inside m hL p g) atTop
      (𝓝 (distance L (fraction m)^5 * (mixed hg (geom m hL) 1).im)) := by
  have b := tendsto_pow_atTop (show 4*p+2 ≠ 0 by omega) |>.comp (refinement m hL hg).grows
  have u : Tendsto (fun j => inside m hL p g j - scaled m j g hL) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa only [Real.norm_eq_abs,Function.comp_apply] using error_bound m hL hg p)
      ((tendsto_const_nhds (x := allowance m g L)).div_atTop b)
  simpa only [sub_add_cancel,zero_add] using u.add (scaled_limit m hg hL)

theorem signal_of_inside (hg : 0 < g) (p : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (h : ∃ᶠ j in atTop, inside m hL p g j ≤ -δ) :
    Signal hg (geom m hL) := by
  have v := (le_of_tendsto_of_frequently (inside_limit m hL hg p) h).trans_lt (neg_neg_of_pos hδ)
  exact signal_of_negative hg _ (neg_of_mul_neg_right v (pow_pos (geom m hL).distance_pos 5).le)

#print axioms refinement
#print axioms error_bound
#print axioms inside_limit
#print axioms signal_of_inside

end YMCS.Torus.ParityClover.Grid
end
