import DirectFactor
import MutualFactor
import SparseTrace
/-!
# One geometric bound per labeled triangle
-/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical Matrix
namespace YMCS.CloverTail.Spatial
open Convolution
open YMCS.Torus
open YMCS.AnalyticHistory.Powers (Face feet)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.Ward.Path (offset locate)
variable {N : Shape}

open YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier (Point)
open YMCS.CloverTail.Gaussian (trilinear)
open YMCS.Torus.ParityClover.Grid.Aligned (factor)
open YMCS.Torus.ParityClover.Grid (meshIndex)

variable {m l : ℕ+} {w a i j : ℕ} {A B c g : ℝ} {F C D K : Kernel (cube m)}

theorem leaf_product (ha : 0 < A) (hc : 0 < c) (hb : 0 < B)
    (f : Cov A c (len l a) F) (u : Cov A c (len l i) C) (v : Cov A c (len l j) D)
    (k : Regular B K) (s : Kᵀ = K)
    (x y : Point m) (h : len l w ≤ sep x y) :
    |len l w ^ 5 * (markMatrix x false * (F * (markMatrix y true * (D*K*C)))).trace| ≤
      9 * (direct A c * indirect A B c * rate l ^ exponent w a i j) := by
  apply two_marks
  intro p q r t hp hq hr ht
  have z := direct_bound ha hc f q r (h.trans (lost_four hq hr))
  have h' : len l w ≤ sep y x := by rwa [Spatial.symm]
  have e := mutual_bound ha hc hb v u k s t p (h'.trans (lost_four ht hp))
  rw [max_comm j i,gap_comm i j] at e
  have z₀ := len_pos l w
  have b := mul_le_mul z e (by positivity) (by have := direct_pos ha hc; have := rate_pos l; positivity)
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos z₀ 5),exponent,pow_add _ (2 * gap a w + gap (max i j) w),
    pow_add]
  rw [pow_add] at b
  refine le_trans (le_of_eq ?_) (b.trans_eq ?_)
  · ring
  · ring

def price (g A B c : ℝ) := 64*g * 9 * (direct A c * indirect A B c)

lemma price_pos (hg : 0 < g) (ha : 0 < A) (hc : 0 < c) (hb : 0 < B) :
    0 < price g A B c :=
  mul_pos (by positivity) (mul_pos (direct_pos ha hc) (mutual_pos ha hc hb))

lemma scale_factor (g : ℝ) (l : ℕ+) (w : ℕ) : factor g l w * 8 = 64*g * len l w ^ 5 := by
  have e : 0 < l.val^w := pow_pos l.property _
  rw [factor,YMCS.Torus.ParityClover.Grid.gap,meshIndex,Nat.sub_add_cancel e,len]
  push_cast
  ring

lemma rotate_trace {ι : Type} [Fintype ι] (K X Y F C D : Matrix ι ι ℝ) :
    (K*C*X*F*Y*D).trace = (X * (F * (Y * (D*K*C)))).trace := by
  rw [Matrix.mul_assoc (K*C) X,Matrix.mul_assoc (K*C) (X*F),
    Matrix.mul_assoc (K*C) (X*F*Y),Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem label_bound (hg : 0 < g) (ha : 0 < A) (hc : 0 < c) (hb : 0 < B)
    (f : Cov A c (len l a) F) (u : Cov A c (len l i) C) (v : Cov A c (len l j) D)
    (k : Regular B K) (s : Kᵀ = K)
    (x y : Point m) (h : len l w ≤ sep x y) :
    |trilinear K (markMatrix x false) (markMatrix y true) (factor g l w) F C D| ≤
      price g A B c * rate l ^ exponent w a i j := by
  let X := markMatrix x false
  let Y := markMatrix y true
  change |factor g l w * (8 * (K*C*X*F*Y*D).trace)| ≤ _
  rw [← mul_assoc,scale_factor,rotate_trace,mul_assoc,abs_mul,abs_of_pos
    (show 0 < 64*g by positivity)]
  refine (mul_le_mul_of_nonneg_left (leaf_product ha hc hb f u v k s x y h)
    (show 0 ≤ 64*g by positivity)).trans_eq ?_
  unfold price
  ring

#print axioms leaf_product
#print axioms label_bound

end YMCS.CloverTail.Spatial
end
