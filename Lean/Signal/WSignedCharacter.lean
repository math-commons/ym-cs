import WSignedConjugate
/-! The connected character coefficient, with the momentum sign fixed by the determinant orientation. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}
open Time.Separation
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (coupling_grows small_product)
variable {l : ℕ+} {h : ℕ+} {t θ α z : ℝ}

namespace IntegerLevel
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.Signal (paired mean_invariant rebased_kernel)
variable {β : ℝ} {a b : ℕ} {j : ℤ}

def mode (N : Shape) (β : ℝ) (j : ℤ) (a : ℕ) (m : Index) (u : ℤ) :=
  coefficient (fun x => reading N β j a a x u - 1) (character N m)

lemma mode_eq (m : Index) (u : ℤ) :
    mode N β k a m u = signal N β k a u (wave m) := by
  simp only [mode,reading_eq,self_response,kernel]
  rfl

lemma reverse_mode (j : ℤ) (m : Index) (u : ℤ) :
    mode N β (-j) a (-m) u = conj (mode N β j a m u) := by
  have e (x : Plane.Base N) : character N (-m) x = conj (character N m x) := by
    change wave (-m) _ = conj (wave m _)
    simp only [wave,ContinuousMap.coe_mk,Pi.neg_apply,fourier_neg,map_mul]
  simp only [mode,coefficient,e,reverse_reading,map_div₀,map_sum,map_natCast,map_mul,map_sub,map_one]

def signed (j : ℤ) (m : Index) := if 0 ≤ j then m else -m

lemma signed_odd (j : ℤ) {m : Index} (p : Odd (m 0)) : Odd (signed j m 0) := by
  unfold signed
  split
  · exact p
  exact p.neg

lemma mode_signed (j : ℤ) (m : Index) (u : ℤ) :
    mode N β j a (signed j m) u =
      (if 0 ≤ j then id else (fun z : ℂ => conj z)) (signal N β j.natAbs a u (wave m)) := by
  rw [signed,← mode_eq]
  split
  · rename_i p
    rw [Int.natCast_natAbs,abs_of_nonneg p]
    rfl
  · rename_i p
    dsimp only
    rw [← reverse_mode,Int.natCast_natAbs,abs_of_nonpos (le_of_not_ge p),neg_neg]

#print axioms mode_signed
#print axioms reverse_mode

end IntegerLevel
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
