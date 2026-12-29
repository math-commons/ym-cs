import ReadBegin

/-!
# Two scalar costs for adding a slab to a cube face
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

lemma len_double (n : ℕ) : length (2*n) = 2*length n := by
  unfold BoxControl.length
  push_cast
  ring

lemma len_half (n : ℕ) : length n = 2*unitSize n := by
  unfold BoxControl.length unitSize
  ring

lemma bill_eq (Z₀ : Period → ℝ) (a b n : ℕ) :
    bill Z₀ a b n (2*n) = Reading.ratio (Stress.rect Z₀) (length n) (length a) (length b) := by
  rw [bill,show 2*n-n=n by omega,len_double,Reading.ratio,← two_mul]

lemma price_eq (Z₀ : Period → ℝ) (a b n : ℕ) :
    priceAt Z₀ a b n (2*n) =
      Reading.change (Stress.rect Z₀) (length n) (length a) (length b) := by
  have v : length (2*(2*n)-n) = 3*length n := by
    rw [show 2*(2*n)-n = 3*n by omega]
    unfold BoxControl.length
    push_cast
    ring
  rw [BoxControl.priceAt,LengthChange.factor,v,show (length n+3*length n)/2 = 2*length n by ring]
  rfl

structure Edge (Z₀ : Period → ℝ) (n a b : ℕ) (J δ : ℝ) : Prop where
  pad : bill Z₀ a b n (2*n) < J^8
  price : |priceAt Z₀ a b n (2*n)| ≤ (4/5*δ)^2

lemma cost_edge (u : Start Z₀ d n J ε) (i : 0 < a) (j : 0 < b)
    (w : loss (reduced (Stress.rect Z₀) d) (unitSize n) (length a) (length b) ≤ δ)
    (s : δ ≤ 1/16) : Edge Z₀ n a b J δ := by
  have h := BoxControl.positive i
  have f := BoxControl.positive j
  have v := ratio_cost u.trace u.pos h f w s
  have k := (nonneg u.trace u.pos h f).trans w
  have p : 0 < (d:ℝ) := by exact_mod_cast u.rank
  constructor
  · rw [bill_eq,reduced_ratio u.rank,len_half]
    refine lt_of_lt_of_le ?_ u.overhead
    rw [show 129*(d:ℝ)/128=d*(129/128) by ring]
    exact (mul_lt_mul_iff_right₀ p).mpr
      (by linarith only [v,pow_le_pow_left₀ k s 2])
  rw [price_eq,← reduced_change _ d,len_half]
  exact (Reading.between u.trace (mul_pos two_pos u.pos) h f).trans v

#print axioms len_double
#print axioms len_half
#print axioms bill_eq
#print axioms price_eq
#print axioms cost_edge

end YMCS.Marked.InfiniteBox.FiniteRead
