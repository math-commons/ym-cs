import LoopTimeTileScale
/-!
# One-plane domination of arbitrary spatial trace changes
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Tile
open Bar (trace bound cycle peel)
variable {i j k : Axis} {c : Cut N} {m n l s : ℕ} {β : ℝ}

lemma spatial (A : Spatial N) : On 2 (0:Site N) A.value := by
  intro U V h
  rw [← insertion_zero,← insertion_zero]
  exact (insertion A 0).depends _ _ h

def distSq (A B : Spatial N) (U : Field N) : ℂ := ↑(‖A.value U - B.value U‖^2)

lemma distance_on (A B : Spatial N) : On 2 (0:Site N) (distSq A B) := by
  intro U V p
  rw [distSq,distSq,spatial _ U V p,spatial B U V p]

lemma dist_cont (A B : Spatial N) : Continuous (distSq A B) :=
  Complex.continuous_ofReal.comp ((A.continuous.sub B.continuous).norm.pow 2)

lemma distance_bound (d : EvenBox N) (b : 1 ≤ β) (l : ℕ) (A B D : Spatial N)
    (h : ∀ U, ‖A.value U - B.value U‖^2 ≤ 2 * (1 - (D.value U).re)) :
    ‖expectation β l (distSq A B)‖ ≤ 2 * ‖expectation β l D.value - 1‖ := by
  let f := fun U => (2:ℂ) * (1 - D.value U)
  have z : 0 ≤ expectation β l (distSq A B) :=
    positive d b l (distance_on _ _) (dist_cont _ _)
      (fun U => by rw [distSq,Complex.nonneg_iff];exact ⟨sq_nonneg _,rfl⟩)
  have q : expectation β l (distSq A B) ≤ expectation β l f := by
    refine mono d b l (distance_on _ _) ?_ (dist_cont _ _)
      (continuous_const.mul (continuous_const.sub D.continuous)) ?_
    · intro U V y
      unfold f
      rw [spatial D U V y]
    intro U
    have r : ((D.value U).re:ℂ) = D.value U := Complex.conj_eq_iff_re.mp (D.real U)
    unfold f
    rw [← r,← sub_nonneg,Complex.nonneg_iff]
    simpa [distSq,-Complex.ofReal_pow] using h U
  have u : expectation β l f = 2 * (1 - expectation β l D.value) := by
    conv_rhs => rw [← unit_mean d b l,minus_mean _ _ continuous_const D.continuous,← Half.factor_out]
  rw [u] at q
  have a := Complex.nonneg_iff.mp z
  have r : ((expectation β l (distSq A B)).re:ℂ) = expectation β l (distSq A B) :=
    Complex.ext rfl a.2
  rw [← r,Complex.norm_of_nonneg a.1,deficit d b l (spatial D)]
  have y := (Complex.nonneg_iff.mp (sub_nonneg.mpr q)).1
  simpa using y

end Tile

#print axioms Tile.spatial
#print axioms Tile.distance_on
#print axioms Tile.dist_cont
#print axioms Tile.distance_bound

end YMCS.Torus.WilsonLoop.Time
