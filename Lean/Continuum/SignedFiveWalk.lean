import SignedFiveCriterion
import ForwardOutput
/-! Localize the coarse prediction comparison to exactly the paths it uses. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Cells Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}

def Calm (U : Field N) (x : Site N) (R : ℕ) (v : ℝ) :=
  ∀ w : List Dir, w.length < R → ∀ i j : Axis,
    defect (face U ((links U).endAt x w) i j) ≤ v

lemma Calm.shorter {U : Field N} {x : Site N} (h : Calm U x R v) (a : m ≤ R) :
    Calm U x m v := fun w b => h w (b.trans_le a)

lemma Calm.walk {U : Field N} {x : Site N} (h : Calm U x R v)
    (p : List Dir) (a : p.length + m ≤ R) : Calm U ((links U).endAt x p) m v := by
  intro q b i j
  have t := h (p ++ q) (by rw [List.length_append]; omega) i j
  simpa [Links.endAt,add_assoc] using t

variable (U : Field N) (x : Site N)
theorem permute_close {p q : List Dir} (e : p.Perm q) (b : 0 ≤ v)
    (h : Calm U x (p.length + q.length + 2) v) :
    op.d ((links U).along x p) ((links U).along x q) ≤
      ((p.length:ℝ)+q.length)^2 * Real.sqrt (2*v) := by
  apply (links U).across op x p q (Real.sqrt_nonneg _)
  · rw [Links.endAt,Links.endAt,(e.map _).sum_eq]
  · exact perm_closed _ e
  · apply local_squares
    intro w a i j
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [wilson_norm]
    exact mul_le_mul_of_nonneg_left (h w a i j) (by norm_num)

lemma short_detour (p q : List Dir) (b : 0 ≤ v)
    (h : Calm U x (2*(p.length+q.length)+2) v) :
    op.d ((links U).along x (p ++ (q ++ rev p))) ((links U).along x q) ≤
      (2*((p.length:ℝ)+q.length))^2 * Real.sqrt (2*v) := by
  have z := permute_close U x (List.perm_append_comm (l₁ := p) (l₂ := q)) b (h.shorter (by simp; omega))
  have m : (links U).endAt x (p ++ q) = (links U).endAt ((links U).endAt x q) p := by
    simp [Links.endAt,add_comm,add_left_comm]
  rw [← List.append_assoc,Links.join,m]
  change op.d (_ * (links U).along _ ((links U).backward p)) _ ≤ _
  rw [((links U).reverse_along _ p).1,← op.right ((links U).along ((links U).endAt x q) p),
    mul_assoc,inv_mul_cancel,mul_one,← Links.join]
  refine z.trans_eq ?_
  simp only [List.length_append,Nat.cast_add]
  ring

end YMCS.Marked.Shell.LocalPhase
end
