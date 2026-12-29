import DegreeSpare
/-!
# Integrate the padding jointly with the signed law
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

lemma lower_cont (p : Degrees M N) (W : Field M) : Continuous fun V => lower p V W :=
  continuous_finsetProd _ fun e _ => (q_cont.comp
    ((continuous_apply e).mul continuous_const)).pow (p e).val

lemma lower_unit (p : Degrees M N) (V W : Field M) : lower p V W ∈ Set.Icc (0:ℝ) 1 :=
  ⟨prod_nonneg fun _ _ => pow_nonneg (q_range _).1 _,
   prod_le_one (fun _ _ => pow_nonneg (q_range _).1 _)
     (fun _ _ => pow_le_one₀ (q_range _).1 (q_range _).2)⟩

def both (p : Degrees M N) (W : Field M) (x : Field M × Field M) :=
  ((lower p x.1 W * fill p x.1 x.2 : ℝ):ℂ)

lemma both_cont (p : Degrees M N) (W : Field M) : Continuous (both p W) := by
  have a (e : Links M) : Continuous (fun x : Field M × Field M => soft (x.1 e*(x.2 e)⁻¹)) :=
    q_cont.comp (((continuous_apply e).comp continuous_fst).mul
      ((continuous_apply e).comp continuous_snd).inv)
  exact Complex.continuous_ofReal.comp (((lower_cont p W).comp continuous_fst).mul
    (continuous_finsetProd _ fun e _ => (a e).pow (N-(p e).val)))

lemma both_int (p : Degrees M N) (W : Field M) (I : Laws M) :
    Integrable (Function.uncurry fun V Y => both p W (V,Y) * I.a V)
      ((prior M).prod (prior M)) := by
  apply (I.ia.comp_fst (prior M)).bdd_mul (c:=1) (both_cont p W).aestronglyMeasurable
  refine Eventually.of_forall fun x => ?_
  have t : fill p x.1 x.2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨prod_nonneg fun _ _ => pow_nonneg (q_range _).1 _,
     prod_le_one (fun _ _ => pow_nonneg (q_range _).1 _)
       (fun _ _ => pow_le_one₀ (q_range _).1 (q_range _).2)⟩
  rw [both,Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (lower_unit _ _ _).1 t.1)]
  exact (mul_le_of_le_one_right (lower_unit _ _ _).1 t.2).trans (lower_unit _ _ _).2

#print axioms both_int

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

