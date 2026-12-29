import LoopTimeRankExample
/-!
# Commuting diagonal projections generate stationary two-insertion histories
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

namespace Example
variable {d : ℕ}

def probe (i : Fin d) : Mat d :=
  Matrix.diagonal fun j => if i.castSucc = j then 1 else 0

lemma commute (i j : Fin d) : Commute (probe i) (probe j) := by
  change probe i * probe j = probe j * probe i
  simp only [probe,diagonal_mul_diagonal]
  congr 1
  funext a
  exact mul_comm _ _

lemma idempotent (i : Fin d) : probe i * probe i = probe i := by
  simp only [probe,diagonal_mul_diagonal]
  congr 1
  funext a
  split <;> simp

lemma hermitian (i : Fin d) : (probe i)ᴴ = probe i := by
  ext a b
  simp [probe,diagonal_apply]
  split <;> split_ifs <;> simp_all

lemma bracket (X Y : Mat d) (i : Fin d) (a b : Fin (d+1)) :
    (X * probe i * Y) a b = X a i.castSucc * Y i.castSucc b := by
  rw [Matrix.mul_apply]
  simp [probe,mul_diagonal,ite_mul,mul_ite]

def history (v : Fin d × Fin d) := P d * probe v.1 * P d * probe v.2 * P d

lemma entry (v : Fin d × Fin d) (a b : Fin (d+1)) :
    history v a b = P d a v.1.castSucc * P d v.1.castSucc v.2.castSucc * P d v.2.castSucc b := by
  rw [history,bracket,bracket]

lemma fixed (v : Fin d × Fin d) (n : ℕ) :
    P d ^ (n+1) * history v * P d ^ (n+1) = history v := by
  rw [powers,history]
  simp only [← Matrix.mul_assoc,projected]
  rw [Matrix.mul_assoc _ (P d) (P d),projected]

end Example

#print axioms Example.commute
#print axioms Example.idempotent
#print axioms Example.hermitian
#print axioms Example.bracket
#print axioms Example.entry
#print axioms Example.fixed

end YMCS.Torus.WilsonLoop.Time
