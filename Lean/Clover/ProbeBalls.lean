import ProbeTrade
/-!
# Product balls in Haar measure with arbitrary centres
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

def box (M : Shape) (w : ℝ) := Patch.centered (N:=M) univ w
def hits (V : Field M) (w : ℝ) := Patch.near univ w V
def localHaar (M : Shape) (w : ℝ) := (prior M).restrict (box M w)
instance (M : Shape) (w : ℝ) : IsFiniteMeasure (localHaar M w) := by
  unfold localHaar
  infer_instance

lemma mass (M : Shape) (w : ℝ) :
    (localHaar M w).real Set.univ = smallMass w ^ Fintype.card (Links M) := by
  rw [localHaar, Measure.real,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  exact (Patch.center_mass univ w).trans (by rw [card_univ])

lemma small {u : ℝ} (hu : 0 < u) (hh : 2 ≤ u*h) :
    ∀ᵐ g ∂localHaar M (u⁻¹^2), Near h g := by
  filter_upwards [ae_restrict_mem (Patch.center_meas (N:=M) univ (u⁻¹^2))] with g hg
  intro e
  have t := hg e (Set.mem_univ e)
  simp only [mem_univ, ↓reduceIte] at t
  change defect (g e) ≤ u⁻¹^2 at t
  have v : 2 * u⁻¹ ≤ h := by
    rw [← div_eq_mul_inv, div_le_iff₀ hu, mul_comm]
    exact hh
  rw [norm_sub_rev]
  have z : ‖(g e).val - 1‖^2 = 2 * defect (g e) := wilson_norm _
  refine le_trans ?_ v
  nlinarith only [t,z,sq_nonneg u⁻¹,inv_pos.mpr hu]

lemma same_defect (x y : SU) : defect (x*y*x⁻¹) = defect y := by
  unfold defect
  change 1 - (((x.val*y.val)*(x⁻¹).val).trace.re)/2 = _
  rw [Matrix.trace_mul_comm, ← mul_assoc]
  have e : (x⁻¹).val * x.val = 1 := by
    change (x⁻¹*x).val = _
    rw [inv_mul_cancel]
    rfl
  rw [e,one_mul]

lemma preimage (x y : Field M) (w : ℝ) :
    (fun z => x*z*y) ⁻¹' hits (x*y) w = box M w := by
  ext z
  simp only [hits,box,Patch.near,Patch.centered,Set.mem_preimage,mul_inv_rev,
    mul_assoc, mul_inv_cancel_left,Set.mem_univ_pi, mem_univ,↓reduceIte]
  simp only [smallSet,Set.mem_setOf_eq,Pi.mul_apply,Pi.inv_apply,← mul_assoc,same_defect]

lemma local_integral (x y : Field M) (f : Field M → ℂ) (w : ℝ) :
    (∫ z, f (x*z*y) ∂localHaar M w) = ∫ z in hits (x*y) w, f z ∂prior M := by
  have p : MeasurePreserving (fun z => x*z*y) (prior M) (prior M) := fixed_frame _ _
  have e : MeasurableEmbedding (fun z => x*z*y) :=
    ((MeasurableEquiv.mulLeft x).trans (MeasurableEquiv.mulRight y)).measurableEmbedding
  simpa only [localHaar,preimage] using p.setIntegral_preimage_emb e f (hits (x*y) w)

#print axioms small
#print axioms local_integral

end Probe
end YMCS.Level.PureGuard
