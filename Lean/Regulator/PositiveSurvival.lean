import ComplementTest
import GridTests
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Real
variable {p : Budget} {B F : ℝ} {N : Shape} {W : Laws N}

def Saved (W : Laws N) (Y : Laws M) (D : ℝ) :=
  (W.zE - Y.zE) / W.zE ≤ exp (-D) ∧ (W.zP - Y.zP) / W.zP ≤ exp (-D)

namespace Saved

lemma smaller (h : p.large B) (g : (1+p.a)*B ≤ F) :
    2*exp (-(p.d*F)) ≤ exp (-(p.d*B)) := by
  have k : B ≤ p.a*B := le_mul_of_one_le_left h.1.le p.growth
  have m : p.η ≤ p.d := by
    have v := mul_nonneg (add_nonneg (div_nonneg p.cost p.ap.le) p.tilt) p.vol
    linarith only [v,p.margin,p.tail]
  have a := mul_le_mul m (show B ≤ F - B by linarith only [k,g]) h.1.le p.tail
  rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,exp_le_exp]
  linarith only [a,h.2]

lemma add {Z E T D d : ℝ} (x : (Z-E)/Z ≤ exp (-D)) (y : (E-T)/Z ≤ exp (-D))
    (m : 2*exp (-D) ≤ exp (-d)) : (Z-T)/Z ≤ exp (-d) := by
  rw [show Z-T = (Z-E)+(E-T) by abel,add_div]
  linarith only [x,y,m]

theorem advance {Y : Laws (fine l M)} {c : Cut l M} {hs : 0 ≤ s}
    (h : Saved W Y (p.d*F)) (r : (c.fail hs).rare W Y (p.d*F))
    (b : p.large B) (g : (1+p.a)*B ≤ F) :
    Saved W (Y.out c hs) (p.d*B) := by
  rw [Test.rare,c.omit_pure,c.omit_pair] at r
  exact ⟨add h.1 r.1 (smaller b g),add h.2 r.2 (smaller b g)⟩

theorem finish {Y : Laws M} {f : Test M} {D : ℝ}
    (h : Saved W Y D) (r : f.rest.rare W Y D) (w : W.positive)
    (m : 2*exp (-D) ≤ 1/10) :
    W.zE ≤ f.pure Y + W.zE/10 ∧ W.zP ≤ f.doubled Y + W.zP/10 := by
  rw [Test.rare,Test.rest_pure,Test.rest_pair] at r
  have k {Z E T : ℝ} (u : 0 < Z)
      (x : (Z-E)/Z ≤ exp (-D)) (y : (E-T)/Z ≤ exp (-D)) :
      Z ≤ T + Z/10 := by
    linarith only [(div_le_iff₀ u).mp x,(div_le_iff₀ u).mp y,mul_le_mul_of_nonneg_right m u.le]
  exact ⟨k w.1 h.1 r.1,k w.2 h.2 r.2⟩

end Saved

end
end YMCS.Torus.Vacuum.Comparison
