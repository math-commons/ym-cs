import UncutLoss
import TerminalFloor
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}

/-- Compare the original partition function to the actual center value.
The lower and upper powers correspond to the independent Haar links
and the pivot faces respectively. -/
def CenterRange (M : Shape) (B C D z f : ℝ) :=
  log f + floorLog M C 0 D (√B) ≤ log z ∧
  log z ≤ log f + roofLog M C D (√B) + log 2

theorem LinkBall.center (e : LinkBall F B C (t+2*c^2))
    (v : Wide M) (a : Prices c D) (h : 1 ≤ B) (q : 0 ≤ t)
    (p : ∀ U, 0 ≤ F U) (m : Integrable F (prior M))
    (g : ∀ k U, F (rotate k U) = F U) (u : (∫ U, F U ∂prior M) ≤ z) (y : 0 < z)
    (s : (z-(∫ U, F U ∂prior M))/z ≤ exp (-A)) (o : exp (-A) ≤ 1/2) :
    CenterRange M B C D z (F 1) := by
  have b : B = (√B)^2 := (sq_sqrt (zero_le_one.trans h)).symm
  have l := (e.lower v a (one_le_sqrt.mpr h) b p m g).trans u
  have w := e.roof.unweighted v a (one_le_sqrt.mpr h) b p m q
  have r : z ≤ F 1 * exp (roofLog M C D (√B)) * 2 := by
    linarith only [(div_le_iff₀ y).mp (s.trans o),w]
  have j : 0 < F 1 := pos_of_mul_pos_left
    (pos_of_mul_pos_left (y.trans_le r) (by norm_num : (0:ℝ) ≤ 2)) (exp_pos _).le
  have a₀ := log_le_log (mul_pos j (exp_pos _)) l
  have a₁ := log_le_log y r
  rw [log_mul j.ne' (exp_pos _).ne',log_exp] at a₀
  rw [log_mul (by positivity) (by norm_num),log_mul j.ne' (exp_pos _).ne',log_exp] at a₁
  exact ⟨a₀,a₁⟩

/-- One bounded reference calculation supplies both positive center comparisons. -/
structure BallPair (Y : Laws M) (B C c t : ℝ) : Prop where
  width : Wide M
  regular : Y.Regular
  empty : LinkBall Y.e B C (t+2*c^2)
  pair : LinkBall Y.p B C (t+2*c^2)

theorem BallPair.calibrate (h : BallPair Y B C c t) (a : Prices c D)
    (b : 1 ≤ B) (q : 0 ≤ t) (v : Run W X Y) (g : W.good) (w : W.positive)
    (s : Saved W Y A) (o : exp (-A) ≤ 1/2) :
    CenterRange M B C D W.zE (Y.e 1) ∧ CenterRange M B C D W.zP (Y.p 1) := by
  have k := (v.pairs g).1
  have m := v.subprobability g
  exact ⟨h.empty.center h.width a b q (fun U => (k U).left) Y.ie
    (fun j U => Complex.ofReal_injective (h.regular.e.inv j U)) m.1 w.1 s.1 o,
    h.pair.center h.width a b q (fun U => (k U).right) Y.ip
    (fun j U => Complex.ofReal_injective (h.regular.p.inv j U)) m.2 w.2 s.2 o⟩

theorem BallPair.moments (h : BallPair Y B C c t) (a : Prices c D)
    (b : 1 ≤ B) (v : Run W X Y) (g : W.good) (w : W.positive) :
    BothMoments W Y t B (treePrice M B C 0 D) := by
  have k := (v.pairs g).1
  have m := v.subprobability g
  exact ⟨h.empty.relative h.width a b (fun U => (k U).left) Y.ie
    (fun j U => Complex.ofReal_injective (h.regular.e.inv j U)) m.1 w.1,
    h.pair.relative h.width a b (fun U => (k U).right) Y.ip
    (fun j U => Complex.ofReal_injective (h.regular.p.inv j U)) m.2 w.2⟩

end
end YMCS.Torus.Vacuum.Forest
