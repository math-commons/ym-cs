import CircuitModulus
/-!
# The invariant probe has the same modulus on a single changed link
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

lemma word_modulus (p : Index M N) (X Y : Field M) (e : Links M)
    (h : ∀ f, f ≠ e → X f = Y f) :
    |word p X-word p Y| ≤ √((N:ℝ)*defect (X e*(Y e)⁻¹)) := by
  have r : (∏ f ∈ univ.erase e, atom (p f) (X f)) =
      ∏ f ∈ univ.erase e, atom (p f) (Y f) :=
    prod_congr rfl fun f a => by rw [h f (mem_erase.mp a).1]
  rw [word,word,← prod_erase_mul _ _ (mem_univ e),
    ← prod_erase_mul _ (fun f => atom (p f) (Y f)) (mem_univ e),r,← mul_sub,abs_mul,abs_prod]
  exact (mul_le_of_le_one_left (abs_nonneg _) (prod_le_one (fun _ _ => abs_nonneg _)
    (fun _ _ => unit_atom _ _))).trans (modulus _ _ _)

lemma defect_rotate (X Y : Field M) (g : Frames M) (e : Links M) :
    defect (Torus.rotate g X e * (Torus.rotate g Y e)⁻¹) =
      defect (X e*(Y e)⁻¹) := by
  have r : Torus.rotate g X e * (Torus.rotate g Y e)⁻¹ =
      g e.1 * (X e*(Y e)⁻¹)*(g e.1)⁻¹ := by unfold Torus.rotate; group
  rw [r,Probe.same_defect]

theorem mean_modulus (p : Index M N) (X Y : Field M) (e : Links M)
    (h : ∀ f, f ≠ e → X f = Y f) :
    ‖mean p X-mean p Y‖ ≤ √((N:ℝ)*defect (X e*(Y e)⁻¹)) := by
  have v (V : Field M) : Integrable (fun g => (word p (Torus.rotate g V):ℂ)) (Slice.law (Site M)) :=
    ((Complex.continuous_ofReal.comp (word_cont p)).comp
      (rotate_cont V)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have u (g : Frames M) :
      ‖(word p (Torus.rotate g X):ℂ)-(word p (Torus.rotate g Y):ℂ)‖ ≤
        √((N:ℝ)*defect (X e*(Y e)⁻¹)) := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← defect_rotate X Y g e]
    apply word_modulus
    intro f a
    simp only [Torus.rotate,h f a]
  rw [mean,mean,← integral_sub (v X) (v Y)]
  refine (norm_integral_le_integral_norm _).trans ?_
  simpa only [integral_const,probReal_univ,one_smul,Pi.sub_apply] using
    integral_mono ((v X).sub (v Y)).norm (integrable_const _) u

#print axioms mean_modulus

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard
