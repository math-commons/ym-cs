import BellBand
/-!
# A quadratic support point away from both ends of the interval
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

def tax (k : ℤ) (D w : ℝ) := 16 * price k D / w

lemma tax_pos (k : ℤ) (D : ℝ) (e : 0 < w) : 0 < tax k D w :=
  div_pos (mul_pos (by norm_num) (price_pos _ _)) e

def score (N : Shape) (k : ℤ) (β D w x : ℝ) :=
  value N k (β*x) - V N * tax k D w * (x - (1+w/2))^2

structure Peak (N : Shape) (k : ℤ) (β D w x : ℝ) : Prop where
  band : Band N β
  width : 0 < w
  small : w ≤ 1
  inner : |x-(1+w/2)| ≤ w/4
  high : IsMaxOn (score N k β D w) (Set.Icc 1 (1+w)) x

theorem peak (u : Band N β) (p : Prices 1 D) (k : ℤ) (e : 0 < w) (a : w ≤ 1) :
    ∃ x, Peak N k β D w x := by
  have y : 1+w/2 ∈ Set.Icc 1 (1+w) := ⟨by linarith,by linarith⟩
  have f : ContinuousOn (score N k β D w) (Set.Icc 1 (1+w)) := by
    intro t j
    have z := raised u a j
    have b := Stencil.logarithmic N k (show 0 ≤ β*t by linarith only [z.2.1])
    have r : ContinuousAt (fun x => value N k (β*x)) t :=
      b.continuousAt.comp (f:=fun x => β*x) (by fun_prop)
    exact (r.sub (by fun_prop : ContinuousAt (fun x => V N * tax k D w * (x-(1+w/2))^2) t)).continuousWithinAt
  obtain ⟨x,j,v⟩ := isCompact_Icc.exists_isMaxOn ⟨_,y⟩ f
  refine ⟨x,u,e,a,?_,v⟩
  have z := isMaxOn_iff.mp v _ y
  simp only [score,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero] at z
  have l : V N * tax k D w * (x-(1+w/2))^2 ≤ V N * price k D * w := by
    linarith only [z,difference u p k a j y]
  have s := mul_pos (Vpos N) (tax_pos k D e)
  have d : V N * price k D * w = V N * tax k D w * (w/4)^2 := by
    unfold tax
    field_simp
    ring
  rw [d] at l
  have t := le_of_mul_le_mul_left l s
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

lemma Peak.in_band (v : Peak N k β D w x) : x ∈ Set.Icc 1 (1+w) := by
  obtain ⟨l,r⟩ := abs_le.mp v.inner
  constructor <;> linarith [v.width]

lemma Peak.shift (v : Peak N k β D w x) (u : |s| ≤ w/4) : x+s ∈ Set.Icc 1 (1+w) := by
  obtain ⟨l,r⟩ := abs_le.mp v.inner
  obtain ⟨m,n⟩ := abs_le.mp u
  constructor <;> linarith

theorem Peak.support (v : Peak N k β D w x) (u : |s| ≤ w/4) :
    chord N k (β*x) (β*s) ≤ 2 * V N * tax k D w * s^2 := by
  have l := isMaxOn_iff.mp v.high _ (v.shift u)
  have r := isMaxOn_iff.mp v.high _ (v.shift (s:=-s) (by rwa [abs_neg]))
  unfold score at l r
  rw [chord,← mul_add,← mul_sub,sub_eq_add_neg x]
  linarith only [l,r]

#print axioms tax_pos
#print axioms peak
#print axioms Peak.in_band
#print axioms Peak.shift
#print axioms Peak.support
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
