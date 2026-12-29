import CircuitCriterion
/-!
# Center signs of an individual link atom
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

variable {L : Shape} {T : Field L → Field M}
open Signal

open SiteCut SiteCut.Paired.Axes
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial

namespace Based
open YMCS.LatticePaths
variable {U : Field L → Field M} {J : Laws L}

open Matrix

def minus : SU := ⟨-(1:Block),by
  have h : QuaternionForm (-(1:Block)) := by constructor <;> simp
  have d : (-(1:Block)).det = 1 := by simp [Matrix.det_fin_two]
  refine mem_specialUnitaryGroup_iff.mpr ⟨mem_unitaryGroup_iff.mpr ?_,d⟩
  rw [star_eq_conjTranspose,quaternion_adjugate h,Matrix.mul_adjugate,d,one_smul]⟩

lemma minus_central (x : SU) : x*minus = minus*x := by
  apply Subtype.ext
  change x.val * (-(1:Block)) = (-(1:Block))*x.val
  simp

lemma minus_two : minus * minus = 1 := by
  apply Subtype.ext
  change (-(1:Block)) * (-(1:Block)) = 1
  simp

lemma minus_inv : minus⁻¹ = minus := inv_eq_of_mul_eq_one_right minus_two

def polarity (i : Fin 5) : ℝ := if i = 0 then 1 else -1

def sign (p : Counts N) := ∏ i, polarity i ^ (p i).val

lemma axis_sign (g : SU) (i : Fin 5) : axis (minus*g) i = polarity i * axis g i := by
  have e : (minus*g).val = -g.val := by change (-(1:Block))*g.val = _; simp
  fin_cases i <;> simp [axis,e,polarity,neg_div]

lemma atom_sign (p : Counts N) (g : SU) : atom p (minus*g) = sign p * atom p g := by
  simp only [atom,mono,axis_sign,mul_pow,prod_mul_distrib,sign]
  ring

#print axioms atom_sign

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

