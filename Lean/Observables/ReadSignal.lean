import ReadLimit

/-!
# Two readings of the same word detect an excitation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead
open MeasureTheory
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length priceAt)
open ThermalBound (Scalar)
open Five Five.Exterior
open scoped InnerProductSpace ComplexConjugate ComplexOrder
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K J ε : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m} {Z₀ : Period → ℝ} {α C : ℝ}
open YMCS.Five.Exterior.Slab YMCS.Five.Exterior.Slab.Reading
open Five.Exterior.LimitRank
variable {δ : ℝ}

open scoped NNReal

def placedPair (x y : StateWord) :=
  let Q := pair x.data y.data
  shift Q (offset Q)

lemma validPair (x y : StateWord) : Valid (placedPair x y) :=
  moved (pair_inj x.upper y.upper)

lemma kernel_placed (l : ℕ) (x y : StateWord) :
    kernel l x y = InfiniteBox.sign y.data * plane l (placedPair x y) :=
  congrArg (InfiniteBox.sign y.data * ·)
    (plane_translate l (pair_inj x.upper y.upper) _)

lemma parity_unit (y : StateWord) : ‖InfiniteBox.sign y.data‖ = 1 := by
  have p (j : Fin y.count) : ‖parity 2 (y.data.labels j)‖ = 1 := by
    unfold parity;split <;> simp
  simp [InfiniteBox.sign,norm_prod,p]

theorem tests (s : Scalar l r) :
    Survives l ↔ ∃ x, plane l (placedPair x x) ≠ plane l (placedPair (advance x 1) x) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,fun e => ?_⟩
    have y : kernel l x x = kernel l (advance x 1) x := by rw [kernel_placed,e,← kernel_placed]
    have b : (kernel l (advance x 1) (advance x 1)).re ≤ (kernel l x x).re :=
      diagonal_le s x.upper (show (0:ℝ) ≤ (↑(1:ℝ≥0):ℝ) from by positivity)
    rw [signal_read s,adjoint s (advance x 1) x,Complex.conj_re,← y] at h
    linarith only [h,b]
  rintro ⟨x,h⟩
  obtain ⟨_,_,V,n,i,c,B,ψ,t⟩ := construct s
  refine ⟨x,?_⟩
  rw [at_zero B t.products t.shifts,CommonTime.delta,t.shifts.2]
  apply sq_pos_of_ne_zero
  intro v
  have y : ψ x = ψ (advance x 1) := sub_eq_zero.mp (norm_eq_zero.mp v)
  have b : kernel l x x = kernel l (advance x 1) x := by
    rw [← t.products.inner,← t.products.inner,y]
  have z : InfiniteBox.sign x.data ≠ 0 := norm_pos_iff.mp ((parity_unit x).symm ▸ one_pos)
  rw [kernel_placed,kernel_placed l (advance x 1)] at b
  exact h (mul_left_cancel₀ z b)

#print axioms validPair
#print axioms kernel_placed
#print axioms parity_unit
#print axioms tests

end YMCS.Marked.InfiniteBox.FiniteRead
