import JetLeakage
/-!
# A history of centered mixed fields

Gluing takes place at the level of laws and functions on configurations.
The fields outside a regular region need not equal any analytic extension.
All constants in Controls are independent of the mesh and the separation.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Cluster
open PairStep PairStep.Inherited PairStep.Inherited.Transport
open YMCS.Curvature.Scales

structure Sample where
  grid : Shape
  law : Laws grid
  field : Field grid → ℂ

def Sample.read (u : Sample) := u.law.normalizedProbe u.field

structure Controls where
  c : ℝ
  K : ℝ
  δ : ℝ
  B : ℝ
  U : ℝ
  η : ℝ
  m : ℕ
  F : ℝ
  P : ℝ
  M : ℝ
  hc : 0 < c
  hd : 0 < δ
  hb : 0 ≤ B
  hu : 0 ≤ U
  he : 0 < η
  hf : 0 ≤ F
  hp : 0 ≤ P
  hm : 0 ≤ M

namespace Controls
variable (p : Controls)

def finalPrice := 2 * p.U * p.F^(p.m+3) + p.P

lemma finalPrice_nn : 0 ≤ p.finalPrice :=
  add_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.hu) (pow_nonneg p.hf _)) p.hp

def high := PairStep.budget p.c p.K p.δ 2 + Inherited.budget p.c p.B p.δ 2

def rough := losses p.U p.η p.m + p.finalPrice * p.M

lemma high_nn : 0 ≤ p.high :=
  add_nonneg (PairStep.budget_nonneg p.hc p.hd _) (Inherited.budget_nonneg p.hc p.hd p.hb _)

lemma rough_nn : 0 ≤ p.rough :=
  add_nonneg (losses_nonneg p.hu p.he _) (mul_nonneg p.finalPrice_nn p.hm)

end Controls

structure History (k : ℤ) (p : Controls) (z : ℝ) (start : Sample) where
  n : ℕ
  path : ℕ → Sample
  first : path 0 = start
  T : Fin (n+1) → PairStep k
  A : ∀ i, Inherited (T i)
  v : ∀ i, Inherited.Transport (A i)
  x : ℕ → ℝ
  input : ∀ i : Fin (n+1), path i = ⟨_,(v i).I,(A i).centered⟩
  output : ∀ i : Fin (n+1), path (i.val+1) = ⟨_,(v i).whole,(v i).residual⟩
  physical : Physical T x z p.c p.K p.δ
  inherited : Sizes A x p.c p.B
  caps : Caps v x p.U p.η p.m
  coarse : (T (Fin.last n)).output ≤ p.F
  product : ‖alone (T (Fin.last n))‖ ≤ p.P * z^3
  mass : (v (Fin.last n)).massCost ≤ p.M

namespace History
variable {k : ℤ} {p : Controls} {z : ℝ} {start : Sample} (h : Cluster.History k p z start)

theorem terminal_price (hz : 0 ≤ z) :
    ‖(h.path (h.n+1)).read‖ ≤ p.finalPrice * p.M * z^3 := by
  let i := Fin.last h.n
  have f := Inherited.output_pos (h.T i)
  have b : (h.v i).b ≤ p.U * p.F^(p.m+3) * z^3 := by
    refine (h.caps.power p.hu i).trans ?_
    rw [h.physical.spacing i]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ f.le h.coarse (p.m+3)) p.hu) (pow_nonneg hz 3))
    change _ = p.U * (h.T i).output^(p.m+3) * z^3
    rw [pow_add]
    ring
  have a : PricedField (p.finalPrice*z^3) (h.v i).residual := by
    refine ⟨(h.v i).target.1.sub measurable_const,fun V => ?_⟩
    rw [Inherited.Transport.residual,Inherited.Transport.increment]
    have q := (h.v i).target.2
    refine (norm_sub_le _ _).trans ((add_le_add (q V) (norm_sub_le _ _)).trans ?_)
    have u : ‖alone (h.T i)‖ ≤ p.P * z^3 := h.product
    unfold Controls.finalPrice
    linarith only [u,b,q 1]
  have t := (h.v i).terminal p.finalPrice_nn hz a
  have e : h.path (h.n+1) = ⟨_,(h.v i).whole,(h.v i).residual⟩ := h.output i
  rw [e]
  exact t.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h.mass p.finalPrice_nn) (pow_nonneg hz 3))

#print axioms terminal_price
end History
end Cluster
end YMCS.Marked.XJ.Match.Compatible
end
