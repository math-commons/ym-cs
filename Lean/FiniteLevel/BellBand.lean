import BellMoments
/-!
# A uniform pressure estimate throughout a fixed relative coupling interval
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
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def Band (N : Shape) (β : ℝ) : Prop :=
  EvenBox N ∧ 4 ≤ β ∧ log (2*β) ≤ V N

def price (k : ℤ) (D : ℝ) := 6*exp (Mirror.fee k D)

lemma price_pos (k : ℤ) (D : ℝ) : 0 < price k D := by unfold price;positivity

lemma band_limit (q : Family lmt W b L) : ∀ᶠ i in lmt, Band (W i) (b i) := by
  have l := q.live 0
  have e : ∀ᶠ i in lmt, L 0/16 * (2 * b i) ≤ ((W i 0).val:ℝ) := by
    filter_upwards [q.axis] with i u
    linarith only [u]
  have f := Detour.Sharp.physical (W:=W) 0 (q.escapes.const_mul_atTop two_pos)
    (by positivity) e
  filter_upwards [q.prepaid,f] with i u v
  exact ⟨u.1,u.2.1,v⟩

lemma raised (u : Band N β) (a : w ≤ 1) (j : x ∈ Set.Icc 1 (1+w)) :
    ready N (β*x) := by
  have p : 0 < β := by linarith only [u.2.1]
  have v := le_mul_of_one_le_right p.le j.1
  refine ⟨u.1,u.2.1.trans v,(Real.log_le_log (p.trans_le v) ?_).trans u.2.2⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (j.2.trans (by linarith)) p.le

theorem difference (u : Band N β) (p : Prices 1 D) (k : ℤ) (a : w ≤ 1)
    (j : x ∈ Set.Icc 1 (1+w)) (i : y ∈ Set.Icc 1 (1+w)) :
    value N k (β*x) - value N k (β*y) ≤ V N * price k D * w := by
  have b : 0 < β := by linarith only [u.2.1]
  have r := raised u a j
  have s := raised u a i
  have m := excess_nn u.1 k (show 0 ≤ β*x by linarith only [r.2.1])
    (show 0 ≤ β*y by linarith only [s.2.1])
  have q : |Stencil.slope N k (β*x)| ≤ V N * (price k D / β) :=
    (slope_bound r.1 p r.2.1 (Mirror.fund p k r.2.2)).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (price_pos k D).le b
        (le_mul_of_one_le_right b.le j.1)) (Vpos _).le)
  have e : |β*x-β*y| ≤ β*w := by
    rw [← mul_sub,abs_mul,abs_of_pos b]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) b.le
    constructor <;> linarith only [i.1,i.2,j.1,j.2]
  unfold excess at m
  have y' := (le_abs_self ((β*x-β*y)*Stencil.slope N k (β*x)))
  rw [abs_mul] at y'
  have z := y'.trans (mul_le_mul e q (abs_nonneg _) ((abs_nonneg _).trans e))
  rw [show β*w*(V N * (price k D/β)) = V N * price k D * w by field_simp] at z
  linarith only [z,m]

#print axioms price_pos
#print axioms band_limit
#print axioms raised
#print axioms difference
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
