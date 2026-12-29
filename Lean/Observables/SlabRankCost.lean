import SlabRankSigned

/-!
# Dimensionless rank test via two padding ratios and one Gram determinant
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

def reserve (k δ f p : ℝ) := δ*(k-(1+δ)*(f*(1+p))^2)

def chargeRank (k δ f g p : ℝ) := k*(1+δ)*2*(f*g)*((2+p)*p)

lemma rescale (k δ A B D E L R : ℝ) (a : 0 < A) (b : 0 < B) (d : 0 < D) (e : 0 < E)
    (h : δ*(k*(B/A)^4 - (1+δ)*A^2) * L ≤ leakage k δ (B/A) A B D * R) :
    reserve k δ (A*A/D) (A*D/B^2-1) * (L/E) ≤
      chargeRank k δ (A*A/D) (A*D/E) (A*D/B^2-1) * (R/A) := by
  have u := mul_le_mul_of_nonneg_left h (show 0 ≤ A^4/(B^4*E) by positivity)
  refine le_trans (le_of_eq ?_) (u.trans_eq ?_)
  · unfold reserve
    field_simp
    ring
  unfold chargeRank leakage
  field_simp
  ring

variable {δ : ℝ}

def RankTest (m : ℕ) (δ f g p : ℝ) (L R : (Fin m → ℂ) → ℝ) :=
  ∃ z : Fin m → ℂ, ‖z‖ = 1 ∧ reserve m δ f p * L z ≤ chargeRank m δ f g p * R z

theorem square_rank (v : 0 ≤ β) (q : 0 < m) (l a b : ℕ) (u : s = r+1+r)
    (e : t = r+1+(r+1+r)) (W : Fin m → Port a b r → ℂ) (c : ∀ i, Continuous (W i))
    (y : 0 < δ) :
    RankTest m δ (Padding.factor β l a b r r s) (Padding.factor β l a b r s t)
      (LengthChange.price β l a b r s)
      (fun z => square (count a b t t) β l (blend (central e W) z))
      (fun z => square (count a b r r) β l (blend W z)) := by
  have h : 0 < mass β l a b r s := (strict_trace _ v _).2
  obtain ⟨z,g,k⟩ := signed_rank v q l a b u e W c (mass β l a b r s/mass β l a b r r) y
  refine ⟨z,g,?_⟩
  dsimp only
  rw [squared v,squared v,Complex.div_ofReal_re,Complex.div_ofReal_re]
  exact rescale _ _ _ _ _ _ _ _ (mass_pos v l a b r) h (mass_pos v l a b s)
    (mass_pos v l a b t) k

#print axioms rescale
#print axioms square_rank

end YMCS.Marked.Padding
