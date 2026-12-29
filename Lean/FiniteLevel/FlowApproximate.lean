import FlowStress
/-!
# Approximating the continuum tangent by chords inside the physical interval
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

variable {f g : ℝ → ℝ}

lemma near_slope (d : HasDerivAt f C x) (h : x ∈ Set.Icc (1:ℝ) 2) (a : 0 < δ) :
    ∃ y ∈ Set.Icc (1:ℝ) 2, y ≠ x ∧ |y-x| < δ ∧
      |(f y - f x)/(y-x) - C| < δ := by
  have t : ∀ᶠ y in 𝓝[≠] x, |y-x| < δ ∧ |(f y - f x)/(y-x) - C| < δ := by
    simpa only [Real.dist_eq,slope_def_field,id_eq] using
      ((Metric.tendsto_nhds.mp (tendsto_id.mono_left nhdsWithin_le_nhds) δ a :
        ∀ᶠ y in 𝓝[≠] x, dist y x < δ).and (Metric.tendsto_nhds.mp d.tendsto_slope δ a))
  rcases lt_or_ge x 2 with b|b
  · have u : 𝓝[>] x ≤ 𝓝[≠] x := nhdsWithin_mono _ (fun _ q => (ne_of_gt q))
    obtain ⟨y,v,w⟩ := ((t.filter_mono u).and (eventually_mem_set.mpr (Ioc_mem_nhdsGT b))).exists
    exact ⟨y,⟨h.1.trans w.1.le,w.2⟩,w.1.ne',v⟩
  have u : 𝓝[<] x ≤ 𝓝[≠] x := nhdsWithin_mono _ (fun _ q => ne_of_lt q)
  obtain ⟨y,v,w⟩ := ((t.filter_mono u).and
    (eventually_mem_set.mpr (Ico_mem_nhdsLT (show 1 < x by linarith)))).exists
  exact ⟨y,⟨w.1,w.2.le.trans h.2⟩,w.2.ne,v⟩

lemma lattice_point (d : ∀ t ∈ Set.Icc (1:ℝ) 2, HasDerivAt f (g t) t)
    (p : x ∈ Set.Icc (1:ℝ) 2) (q : y ∈ Set.Icc (1:ℝ) 2) (w : y ≠ x) :
    ∃ z ∈ Set.Icc (1:ℝ) 2, |z-x| ≤ |y-x| ∧ g z = (f y - f x)/(y-x) := by
  rcases lt_or_gt_of_ne w with e|e
  · obtain ⟨z,r,⟨a,b⟩,t⟩ := chord d q p e
    rw [← neg_sub (f x),← neg_sub x y,neg_div_neg_eq]
    refine ⟨z,r,?_,(eq_div_iff (sub_pos.mpr e).ne').mpr t⟩
    rw [abs_of_neg (sub_neg.mpr b),abs_neg,abs_of_pos (sub_pos.mpr e)]
    linarith
  obtain ⟨z,r,⟨a,b⟩,t⟩ := chord d p q e
  refine ⟨z,r,?_,(eq_div_iff (sub_pos.mpr e).ne').mpr t⟩
  rw [abs_of_pos (sub_pos.mpr a),abs_of_pos (sub_pos.mpr e)]
  linarith

#print axioms near_slope
#print axioms lattice_point

end YMCS.Marked.FiniteLevel.Flow
