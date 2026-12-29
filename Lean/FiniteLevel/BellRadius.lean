import BellTilt
/-!
# A smaller physical volume gives a larger complex disk at the same mesh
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

variable (w₁ : Window lmt W k b g) (q : Family lmt W b L)
include w₁ q

lemma Window.control : ∀ᶠ i in lmt, Control (W i) k (b i) (g i) 1 := by
  filter_upwards [w₁.step,w₁.cost 1 one_pos,q.good,(shifted q w₁.scale 1).good] with i a u e j
  exact ⟨e.1,e.2.pos,a,one_pos,j.2.pos.le,u.trans (by norm_num)⟩

theorem Window.chord_limit (v : Family lmt U b H) (R : ℝ) :
    Tendsto (fun i => chord (U i) k (b i) (R*g i) -
      volumeRate (W i) (U i)*chord (W i) k (b i) (R*g i)) lmt (𝓝 0) := by
  have j := (diff_limit q v w₁.scale k R).add (diff_limit q v w₁.scale k (-R))
  rw [zero_add] at j
  refine j.congr fun i => ?_
  simp only [chord,diff,change,neg_mul,sub_neg_eq_add]
  ring

theorem Window.larger (v : Family lmt U b H) (p : 0 < R)
    (a : amount H / amount L = 1/R^2) :
    ∀ᶠ i in lmt, Control (U i) k (b i) (g i) R := by
  have j := (q.rate_limit v).mul_const (R^2/4)
  rw [a,show 1/R^2 * (R^2/4) = 1/4 by field_simp] at j
  have t := (w₁.chord_limit q v R).add j
  rw [zero_add] at t
  filter_upwards [w₁.step,w₁.cost R p,v.good,(shifted v w₁.scale R).good,
    t.eventually (gt_mem_nhds (by norm_num : (1:ℝ)/4 < 1/2))] with i l x e u b
  refine ⟨e.1,e.2.pos,l,p,u.2.pos.le,?_⟩
  linarith only [b,mul_le_mul_of_nonneg_left x (rate_pos (W i) (U i)).le]

theorem Window.volume (R : ℝ) (p : 0 < R) :
    ∃ (U : I → Shape) (H : Period), Family lmt U b H ∧ amount H / amount L = 1/R^2 ∧
      ∀ᶠ i in lmt, Control (U i) k (b i) (g i) R := by
  let H : Period := ![amount L / R^2,1,1]
  have v := amount_pos q.live
  have a : H ∈ sizes := by
    intro i
    fin_cases i <;> simp [H]
    positivity
  have e : amount H / amount L = 1/R^2 := by
    rw [amount,Fin.prod_univ_three]
    change (amount L / R^2 * 1 * 1) / amount L = _
    field_simp
  have f := provide q.escapes a
  exact ⟨_,H,f,e,w₁.larger q f p e⟩

#print axioms Window.control
#print axioms Window.chord_limit
#print axioms Window.larger
#print axioms Window.volume
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
