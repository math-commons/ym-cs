import SlotInvariant
/-!
# Rooted closed transports with fixed common connectors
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

def route (x : Site M) := Cells.ordered (fun i => (x i).val) 0

def connector (V : Field M) : Frames M := fun x =>
  (links V).along 0 (route x)

lemma reach (V : Field M) (x : Site M) : (links V).endAt 0 (route x) = x := by
  change 0 + YMCS.TreeQuotient.offset (Prediction.d M) (Cells.ordered (fun i => (x i).val) 0) = _
  rw [zero_add,Cells.ordered_offset]
  funext i
  simp only [Finset.sum_apply,Pi.zero_apply,zero_smul,sub_zero,Pi.smul_apply,Prediction.d]
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
  · intro j _ ne
    rw [Pi.single_eq_of_ne (Ne.symm ne),smul_zero]
  · simp

lemma connector_frame (g : Frames M) (V : Field M) (x : Site M) :
    connector (Torus.rotate g V) x = g 0 * connector V x * (g x)⁻¹ := by
  rw [connector,rotated_word,reach]
  rfl

def closed (V W : Field M) := Torus.rotate (connector V) W

lemma closed_link (V W : Field M) (e : Links M) :
    closed V W e = (links V).along 0 (route e.1) * W e *
      ((links V).along 0 (route (Torus.step e.1 e.2)))⁻¹ := rfl

lemma transforms (g : Frames M) (V W : Field M) (e : Links M) :
    closed (Torus.rotate g V) (Torus.rotate g W) e =
      g 0 * closed V W e * (g 0)⁻¹ := by
  simp only [closed,Torus.rotate,connector_frame]
  group

lemma change_one (V W : Field M) (A : Finset (Links M)) (e f : Links M) (h : f ≠ e) :
    closed V (blend (insert e A) (fun _ : Field M => W) id V) f =
      closed V (blend A (fun _ : Field M => W) id V) f := by
  simp only [closed_link,blend,mem_insert,h,false_or]

#print axioms transforms
#print axioms change_one

end Based

end Compressed

end LinearDegree

end Replica

end Probe
end YMCS.Level.PureGuard

