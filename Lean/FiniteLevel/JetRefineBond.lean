import JetRefineScales
/-!
# Arbitrary accuracy for the connected field from the generated sources
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History k P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

namespace Trail
variable {t} {m : ℕ} (y : t.Trail m)
variable (v : t.Expansions) (n : ℕ)

lemma high_step (i : Fin (h.n+1)) (q : i.val < m) :
    ‖y.bond (i.val+1) - y.bond i - y.term v n i‖ ≤
      2*(r.major n (h.x i) / (t.frame (i.val+1)).scale^n) := by
  rw [y.bond_out,y.bond_in i q,t.ratio_eq,← t.after i]
  exact (t.edge i).w.high_centered _ _ (v i) (t.edge i).exactStep (y.point i).property n

def sumBond := ∑ i ∈ prefixSet (h.n+1) m, y.term v n i

theorem high_connected (hm : m ≤ h.n+1) (empty : t.Empty) :
    ‖y.bond m - y.sumBond v n‖ ≤ 2*(r.mass n / (t.frame m).scale^n) := by
  have u : (t.frame 0).state.ψ = fun _ => 0 := empty
  have a : y.bond 0 = 0 := by rw [bond,Frame.bond,u]
  rw [← sub_zero (y.bond m),← a,← telescope hm y.bond,sumBond,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i q =>
    y.high_step v n i ((in_prefix i).mp q)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (t.prefix_mass hm n) (by norm_num)

#print axioms high_connected

end Trail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
