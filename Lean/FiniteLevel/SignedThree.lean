import SquareWilsonRank
/-!
# The nonnegative signed comparison after clearing denominators
The two sides of the smallness test have the same total volume.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ShortTrace ConvexMesh
namespace SingleCut

def Ztime (F : Logs) (i : ℕ) := exp (readings F i)
def determinant (F : Logs) := Ztime F 1 * Ztime F 3 - Ztime F 2 ^ 2

structure Inequalities (F : Logs) (r : ℕ) : Prop where
  cap : 8 * Ztime F 1 ^ 2 ≤ (8*(r:ℝ)+1) * Ztime F 2
  difference : 5 * Ztime F 1 ^ 2 * determinant F ≤ window r * Ztime F 2 ^ 3

variable {F : Logs} {r : ℕ}

lemma count_eq (F : Logs) : count F = Ztime F 1 ^ 2 / Ztime F 2 := by
  unfold count headLog Ztime
  rw [exp_sub,two_mul,exp_add,sq]

lemma excess_eq (F : Logs) :
    excess F = Ztime F 1 ^ 2 * determinant F / Ztime F 2 ^ 3 := by
  have z : 0 < Ztime F 2 := exp_pos _
  have t : exp (bend (readings F)) = Ztime F 1 * Ztime F 3 / Ztime F 2 ^ 2 := by
    unfold bend Ztime
    rw [exp_sub,exp_add,two_mul,exp_add,sq]
  rw [excess,count_eq,t,determinant]
  field_simp

theorem determinant_nn (u : Samples (readings F)) : 0 ≤ determinant F := by
  obtain ⟨_,a⟩ := u
  exact sub_nonneg.mpr (moment_mid a (exp_pos _))

theorem test_iff : Test F r ↔ Inequalities F r := by
  have z : 0 < Ztime F 2 := exp_pos _
  have a : count F ≤ (r:ℝ)+1/8 ↔ 8*Ztime F 1^2 ≤ (8*(r:ℝ)+1)*Ztime F 2 := by
    rw [count_eq,div_le_iff₀ z]
    constructor <;> intro h <;> linarith only [h]
  have b : 5*excess F ≤ window r ↔
      5*Ztime F 1^2 * determinant F ≤ window r * Ztime F 2^3 := by
    rw [excess_eq,← mul_div_assoc,div_le_iff₀ (pow_pos z 3),← mul_assoc]
  exact ⟨fun v => ⟨a.mp v.cap,b.mp v.small⟩,fun v => ⟨a.mpr v.cap,b.mpr v.difference⟩⟩

theorem signed_square {B : Schedule} {l : ℕ} :
    B.SquareTest l r ↔ ∃ᶠ j in atTop, Inequalities (B.logs l j) r :=
  ⟨fun h => h.mono fun _ e => test_iff.mp e,fun h => h.mono fun _ e => test_iff.mpr e⟩

lemma Ztime_actual (B : Schedule) (l j : ℕ) {t : ℕ} (p : 0 < t) :
    Ztime (B.logs l j) t =
      (Z (Bridge.Chart.dim (t*B.count j) (4*B.count j) (4*B.count j))
        (beta 1 (B.spacing j)) l).re := by
  have g := B.spacing_pos j
  have w : 0 ≤ beta 1 (B.spacing j) := by unfold beta; positivity
  rw [Ztime,readings,B.log_eq l j p,Schedule.panelLog,Stress.leafLog,
    B.side_exact j (by decide : 0 < 4),exp_log (strict_trace _ w _).2]

end SingleCut

#print axioms SingleCut.count_eq
#print axioms SingleCut.excess_eq
#print axioms SingleCut.determinant_nn
#print axioms SingleCut.test_iff
#print axioms SingleCut.signed_square
#print axioms SingleCut.Ztime_actual

end FiveBox
end YMCS.Marked.FiniteLevel
