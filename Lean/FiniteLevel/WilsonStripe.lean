import MeshStripe
import OrdinaryExchange
/-!
# Intermediate sites of the signed Wilson schedule
Power sums control the sampled direction. Rotating places the
single-site increments in the time direction for midpoint comparisons.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

open Torus.ObservationGrid Torus.ShortTrace Stress ConvexMesh Torus.Bridge.Chart

lemma single_mid {β : ℝ} (p : 0 ≤ β) (k : ℤ) (s m n : ℕ) (v : 0 < s) :
    Mid (fun i => leafLog β k (s+i) m n) := by
  intro i j l h
  have a := (signed p k m n (m:=1) (by decide) 0).middle
    (a:=s+i) (b:=s+j) (c:=s+l) (by omega) (by omega) (by omega)
  simp only [mul_zero,exp_zero,one_mul,mul_one] at a
  apply exp_le_exp.mp
  simp only [leafLog,two_mul,exp_add,exp_log (strict_trace _ p k).2]
  simpa only [sq] using a

namespace Schedule
variable (B : Schedule) (l j x : ℕ)

def pathLog (i t : ℕ) :=
  leafLog (beta 1 (B.spacing j)) l (B.count j * t) (B.side j x).val (B.count j + i)

lemma path_samples (i : ℕ) : Samples (B.pathLog l j x i) := by
  have r := B.spacing_pos j
  have a : 0 ≤ beta 1 (B.spacing j) := by unfold beta; positivity
  exact ⟨_,(bare_valid l (B.side j x).val (B.count j+i) a).sampled (B.count_two j)⟩

lemma path_mid (t : ℕ) : Mid (fun i => B.pathLog l j x i t) := by
  have r := B.spacing_pos j
  have a : 0 ≤ beta 1 (B.spacing j) := by unfold beta; positivity
  have e (i : ℕ) : B.pathLog l j x i t = leafLog (beta 1 (B.spacing j)) l
      (B.count j+i) (B.count j*t) (B.side j x).val := by
    simpa only [ShortTrace.normalized,mul_zero,sub_zero,pathLog,leafLog] using
      rearrange a (l:ℤ) 0 (B.count j*t) (B.side j x).val (B.count j+i)
  simp_rw [e]
  exact single_mid a _ _ _ _ (B.count_pos j)

lemma path_match {i t y : ℕ} (a : 0 < t) (b : 0 < y) (e : B.count j+i = y * B.count j) :
    B.pathLog l j x i t = B.logs l j (t,x,y) := by
  rw [B.log_eq l j a,pathLog,panelLog,B.side_exact j b,e,Nat.mul_comm (B.count j) t]

lemma path_left {t : ℕ} (a : 0 < t) :
    B.pathLog l j x 0 t = B.logs l j (t,x,1) :=
  B.path_match l j x a (by decide) (by omega)

lemma path_right {t : ℕ} (a : 0 < t) :
    B.pathLog l j x (B.count j) t = B.logs l j (t,x,2) :=
  B.path_match l j x a (by decide) (by omega)

lemma path_far {t : ℕ} (a : 0 < t) :
    B.pathLog l j x (B.count j+B.count j) t = B.logs l j (t,x,3) :=
  B.path_match l j x a (by decide) (by omega)

end Schedule

#print axioms single_mid
#print axioms Schedule.path_samples
#print axioms Schedule.path_mid
#print axioms Schedule.path_match

end FiveBox
end YMCS.Marked.FiniteLevel
