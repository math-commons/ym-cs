import WilsonMixedGram
/-!
# Three-column Schwarz estimates and joint Gram restrictions
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Profile
open LatticePaths Vacuum
open YMCS.Marked.FiniteLevel.FiveBox SiteCut
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
variable {N M : Shape} {n a : ℕ} {β : ℝ} {k : ℕ}

open Forest.Fold (roomier)
variable {θ t s : ℝ} {l : ℕ+} {h j : ℕ}

open Time YMCS.Marked
open scoped ComplexOrder
variable (e : EvenBox N) (f : 1 ≤ β) (C : ℕ → Spatial N)
    {A : Type} [Fintype A] (L : A → ℕ) (x : A → ℤ)


lemma unvacuum {B : A → A → ℂ} (h : LinkRP.formPositive (vacuum B)) :
    LinkRP.formPositive B := by
  intro z
  simpa [Fintype.sum_option,vacuum] using h (fun a => a.elim 0 z)

lemma variation {B : Fin 3 → Fin 3 → ℂ} (h : LinkRP.formPositive B) :
    ‖B 0 1-B 0 2‖^2 ≤
    (B 0 0).re * ((B 1 1).re + (B 2 2).re - (B 1 2).re - (B 2 1).re) := by
  let W := !![B 0 0, B 0 1 - B 0 2; B 1 0 - B 2 0, B 1 1+B 2 2-B 1 2-B 2 1]
  have u : LinkRP.formPositive W := by
    intro z
    refine (h ![z 0,z 1,-z 1]).trans_eq ?_
    simp [W,Fin.sum_univ_succ]
    ring
  simpa [W] using LinkRP.schwarz u 0 1

include e f in
lemma across_re (X : Spatial N) (u : ℤ) :
    (across β k X X u).re = normAt β k X u := by
  rw [across_diag,normalized,mean_square X e f,Complex.div_ofReal_re,normAt]

include e f in
theorem mixedMatrix {d : ℤ} (m : d = 0 ∨ d = 1)
    (u : ∀ i, 0 ≤ x i ∧ x i+x i < (N 2).val)
    (nz : ∀ i, shapeMean β k (C (L i)).toContour ≠ 0) :
    LinkRP.formPositive (fun i j =>
      across β k (C (L i)) (C (L j)) (x i+x j+d)) :=
  unvacuum (mixedVacuum e f C L x m u nz)

#print axioms unvacuum
#print axioms variation
#print axioms across_re
#print axioms mixedMatrix
end YMCS.Torus.WilsonLoop.Profile
