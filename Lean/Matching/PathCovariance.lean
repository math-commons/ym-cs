import TrianglePrice
/-!
# The same spatial covariance envelope through the terminal label
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical Matrix
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
open YMCS.Curvature.Block.Matching Cluster
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.CloverTail
open YMCS.CloverTail.Wick (finished)
open YMCS.CloverTail.Gaussian (tri tree trilinear)
open YMCS.AnalyticHistory.Powers (Face)

variable {l : ℕ+} {τ : ℝ} {g L : ℝ}
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b n k : ℕ}

open YMCS.Curvature.Block
open PairStep PairStep.Inherited Transport
open ProbabilityTheory
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path) (ht : 0 < τ) (q : t.Readings)

open YMCS.AnalyticHistory.Powers (feet)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail.Spatial (Cov Kernel Regular len rate)
open Real (exp)

theorem diameter {N : Shape} {m : ℕ+} (e : N = cube m) (x y : Site N) :
    sep x y ≤ 3 * (m.val:ℝ) := by
  subst N
  have h (i : Axis) : (YMCS.Ward.Path.offset x y i).natAbs ≤ m.val := by
    rw [YMCS.Ward.Path.offset,ZMod.valMinAbs_natAbs_eq_min]
    exact le_trans (min_le_left _ _) (ZMod.val_lt _).le
  rw [← Spatial.radius_eq,Spatial.split_radius]
  exact_mod_cast (show (YMCS.Ward.Path.offset x y 0).natAbs +
      (YMCS.Ward.Path.offset x y 1).natAbs + (YMCS.Ward.Path.offset x y 2).natAbs ≤
      3*m.val by have := h 0; have := h 1; have := h 2; omega)

theorem diameter_in_units (x y : Site (t.edge 0).first.grid) :
    sep x y / len l (u+w) ≤ 3 * ((topCount v).val:ℝ) := by
  have d := diameter (A.cube_grid t) x y
  change _ ≤ 3 * (count (separationIndex v l u) (meshIndex l w):ℝ) at d
  rw [mesh_count,Nat.cast_mul,Nat.cast_pow] at d
  apply (div_le_iff₀ (Spatial.len_pos _ _)).mpr
  exact d.trans_eq (by rw [len]; ring)

def padded (v : ℕ+) (τ a c C : ℝ) :=
  a + |stopCost (fun _ => topCount v) τ C| * exp (c * (3 * ((topCount v).val:ℝ)))

variable {a c C : ℝ}
theorem padded_ge (v : ℕ+) (τ a c C : ℝ) : a ≤ padded v τ a c C :=
  le_add_of_nonneg_right (by positivity)

theorem stop_envelope (a₀ : 0 < a) (c₀ : 0 < c) (x y : Site (t.edge 0).first.grid) :
    stopCost (fun _ => topCount v) τ C ≤
      padded v τ a c C * exp (-c * (sep x y / len l (u+w))) := by
  let M := stopCost (fun _ => topCount v) τ C
  let z := 3 * ((topCount v).val:ℝ)
  let d := sep x y / len l (u+w)
  have p : 1 ≤ exp (c*z) * exp (-c*d) := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    have h : d ≤ z := A.diameter_in_units t x y
    nlinarith
  refine (le_abs_self M).trans ((le_mul_of_one_le_right (abs_nonneg M) p).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left a₀.le) (Real.exp_pos _).le

theorem path_covariance (a₀ : 0 < a) (c₀ : 0 < c) (d : CurlBounds S ht g a c C)
    (i : ℕ) (hi : i ≤ w+u) :
    Cov (padded v τ a c C) c (len l i) (A.curls t ht q i) := by
  refine ⟨A.curls_symm t ht q i,?_,?_⟩
  · intro x y
    obtain ⟨m,z⟩ := d A t (t.pairCores q) x y
    rw [curls]
    split_ifs with h
    · refine (m ⟨i,h⟩).trans ?_
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (padded_ge v τ a c C) (pow_nonneg (Spatial.len_pos _ _).le _))
        (Real.exp_pos _).le
    · have b := A.length
      have e : i = u+w := by omega
      subst i
      refine z.trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (A.stop_envelope t a₀ c₀ _ _)
        (pow_nonneg (Spatial.len_pos _ _).le _)
  · intro f b
    rw [curls]
    split_ifs with h
    · exact t.high_cancel ⟨i,h⟩ _ f b.1 b.2.1 b.2.2
    · exact t.end_cancel ht _ f b.1 b.2.1 b.2.2

theorem move_covariance {N M : Shape} (e : N = M) {D : Spatial.Kernel M} {s : ℝ}
    (h : Cov a c s D) : Cov a c s (onFaces e D) := by
  subst N
  exact h

theorem move_trace {N M : Shape} (e : N = M) (K X Y : Spatial.Kernel M) (F G D : Spatial.Kernel N) (b : ℝ) :
    trilinear (onFaces e K) (onFaces e X) (onFaces e Y) b F G D =
      trilinear K X Y b (onFaces e.symm F) (onFaces e.symm G) (onFaces e.symm D) := by
  subst N
  rfl

#print axioms diameter_in_units
#print axioms path_covariance
#print axioms move_trace

end Aligned
end YMCS.Torus.ParityClover.Grid
end
