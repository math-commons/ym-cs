import DegreeCriterion
/-!
# Compress the identical factors of the one-link tensor exactly
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {P : Plan l 1} {m : ℕ} {k : ℤ} {I : Laws M}
variable {X : ℕ → Record} {C : Schur.Cov M} {A₀ : Field M → ℝ} {G : Dens M}
variable {D θ σ : ℝ} {K₀ j : ℕ} {g : Grid D θ K₀ l.val} {R : Shape3}
variable {i : ℕ} {x y : Record}
variable {b₀ : ℕ} {z v : ℝ}

namespace Probe
variable {S K B : ℝ}

namespace Replica
open scoped ComplexConjugate
variable {V₁ V₂ : Field M} {N : ℕ} {g₁ g₂ : SU}

namespace LinearDegree
open SiteCut.Paired
variable {w x₁ y₁ : ℝ} {m : ℕ}

namespace Compressed
variable {b₁ : Fin N → Fin 5}

abbrev Counts (N : ℕ) := Fin 5 → Fin (N+1)

def counts (b : Fin N → Fin 5) : Counts N :=
  fun c => ⟨#{i | b i = c},Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin _))⟩

def size (p : Counts N) : ℕ := #{b | counts b = p}

def mono (p : Counts N) (g : SU) : ℝ := ∏ c, axis g c ^ (p c).val

def atom (p : Counts N) (g : SU) : ℝ := √(size p:ℝ) * mono p g

lemma atom_cont (p : Counts N) : Continuous (atom p) :=
  continuous_const.mul (continuous_finsetProd _ fun c _ => (axis_cont c).pow _)

lemma monomial (b : Fin N → Fin 5) (g : SU) :
    (∏ i, axis g (b i)) = mono (counts b) g := by
  rw [← prod_fiberwise' univ b (axis g)]
  simp only [prod_const,mono,counts]

lemma collapse (g h : SU) (p : Counts N) :
    ∑ b ∈ univ.filter (fun b => counts b = p),
      (∏ i, axis g (b i)) * (∏ i, axis h (b i)) =
        atom p g * atom p h := by
  trans ∑ _b ∈ univ.filter (fun b => counts b = p), mono p g * mono p h
  · exact sum_congr rfl fun b t => by rw [monomial,monomial,(mem_filter.mp t).2]
  rw [sum_const,nsmul_eq_mul,atom,atom]
  change (size p:ℝ)*_ = _
  rw [mul_mul_mul_comm (√(size p:ℝ)),← sq,Real.sq_sqrt (by positivity)]

lemma resolve (g h : SU) (N : ℕ) :
    soft (g*h⁻¹)^N = ∑ p : Counts N, atom p g * atom p h := by
  rw [rank_one,← sum_fiberwise univ counts]
  exact sum_congr rfl fun p _ => collapse _ _ _

lemma unit_atom (p : Counts N) (g : SU) : |atom p g| ≤ 1 := by
  have h : ∑ q : Counts N, atom q g ^ 2 = 1 := by simpa [q_one,sq] using (resolve g g N).symm
  have a := (single_le_sum (f:=fun q => atom q g ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ p)).trans_eq h
  exact abs_le.mpr ⟨by nlinarith only [a],by nlinarith only [a]⟩

#print axioms resolve
#print axioms unit_atom

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

