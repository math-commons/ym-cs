import BellContact
/-!
# The map from maximizing points to centers is a contraction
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

def goodSet (N : Shape) (k : ℤ) (β D w : ℝ) :=
  {x : ℝ | ∃ c, Contact N k β D w c x}

lemma Contact.ordered (v : Contact N k β D w c x) (z : Contact N k β D w C y)
    (e : 0 < w) (j : x < y) : c ≤ C := by
  have a := isMaxOn_iff.mp v.high y z.index
  have b := isMaxOn_iff.mp z.high x v.index
  unfold penalized at a b
  have r := mul_pos (mul_pos (Vpos N) (tax_pos k D e)) (sub_pos.mpr j)
  apply le_of_mul_le_mul_left _ r
  linarith only [a,b]

variable (u : Band N β) (p : Prices 1 D) (e : 0 < w)
include u p e

lemma Contact.stretch (v : Contact N k β D w c x) (z : Contact N k β D w C y)
    (j : x ≤ y) : dist c C ≤ dist x y := by
  rcases j.eq_or_lt with f|f
  · subst y
    rw [← v.recover u p e,← z.recover u p e]
    simp
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (v.ordered z e f)),
    abs_of_nonpos (sub_nonpos.mpr j)]
  have a : 0 < β := by linarith only [u.2.1]
  have d := Facet.monotone u.1 k
    (show β*x ∈ Set.Ioi 0 from mul_pos a (one_pos.trans_le v.index.1))
    (show β*y ∈ Set.Ioi 0 from mul_pos a (one_pos.trans_le z.index.1))
    (mul_le_mul_of_nonneg_left j a.le)
  have h := mul_le_mul_of_nonneg_right d a.le
  rw [v.stationary u p e,z.stationary u p e] at h
  have t := le_of_mul_le_mul_left h (mul_pos (mul_pos two_pos (Vpos N)) (tax_pos k D e))
  linarith only [t]

theorem contract (k : ℤ) :
    LipschitzOnWith 1 (recoverCenter N k β D w) (goodSet N k β D w) := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro x ⟨c,v⟩ y ⟨C,z⟩
  rw [v.recover u p e,z.recover u p e,NNReal.coe_one,one_mul]
  rcases le_total x y with j|j
  · exact v.stretch u p e z j
  rw [dist_comm c C,dist_comm x y]
  exact z.stretch u p e v j

theorem cover (k : ℤ) :
    interiorBand w ⊆ recoverCenter N k β D w '' goodSet N k β D w := by
  intro c j
  obtain ⟨x,v⟩ := select u k D j
  exact ⟨x,⟨c,v⟩,v.recover u p e⟩

#print axioms Contact.ordered
#print axioms Contact.stretch
#print axioms contract
#print axioms cover
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
