import SignedFiveSlopeTree
/-! For the uncut law the finite response polynomial is the derivative of the physical word before scaling. -/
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


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

lemma base_word (a : Wide N) (x : Site N) (p : Label) : LocalWord 1 (baseY x p) := by
  simpa only [mul_one] using (word_empty N).clover a x p

lemma tree_derivative (k : ℤ) (w : Wide N) (a : 0 < b) (e : l.Nodup)
    (h₀ : Continuous F) (u₁ : LocalWord m F) :
    HasDerivAt (polyWord k x p l.toFinset F)
      (sumSlope (Torus.expectation b k) x p l F) b := by
  induction l generalizing m F with
  | nil =>
    unfold polyWord
    simp only [sumSlope,slopeTree,List.toFinset_nil,prod_empty,mul_one]
    exact local_slope u₁ a k
  | cons i l ih =>
    obtain ⟨y,d₀⟩ := List.nodup_cons.mp e
    rw [List.toFinset_cons,show polyWord k x p (insert i l.toFinset) F = _ from
      funext (peel_mean (x:=x) (p:=p) i (by simpa using y) h₀ k),
      sum_step,tree_value d₀ h₀]
    exact (ih (F:=fun U => baseY (x i) (p i) U * F U) d₀ ((base_cont _ _).mul h₀) (u₁.clover w _ _)).sub
      ((local_slope (base_word w (x i) (p i)) a k).mul (ih d₀ h₀ u₁))

theorem tree_drive (k : ℤ) (w : Wide N) (a : 0 < b) (x : Fin n → Site N) (p : Fin n → Label) :
    sumSlope (Torus.expectation b k) x p univ.toList (fun _ => 1) =
      polyDrive k x p univ (fun _ => 1) b := by
  have z := tree_derivative (x:=x) (p:=p) k w a univ.nodup_toList
    continuous_const (word_empty N)
  rw [toList_toFinset] at z
  exact z.unique (drive_derivative k a continuous_const (fun _ => norm_one.le))

theorem site_drive (k : ℤ) (w : Wide N) (a : 0 < b) (x : Site N) (p : Label) :
    6*(∑ y, siteDrive (Torus.expectation b k) y (baseY x p)) = meanDrive k x p b :=
  (local_slope (base_word w x p) a k).unique (meanDrive_deriv k x p a)

end YMCS.Marked.Shell.LocalPhase
end
