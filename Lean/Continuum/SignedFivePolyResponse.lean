import SignedFiveHeatResponse
/-! Differentiate the signed law and the moving subtractions separately. -/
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

def lawDrive (k : ℤ) (x : Fin n → Site N) (p : Fin n → Label)
    (S : Finset (Fin n)) (F : Field N → ℂ) (b : ℝ) :=
  polyWord k x p S F b * totalHeat N k b - polyWord k x p S (withEnergy F) b

def centerDrive (k : ℤ) (x : Fin n → Site N) (p : Fin n → Label)
    (S : Finset (Fin n)) (F : Field N → ℂ) (b : ℝ) :=
  ∑ i ∈ S, meanDrive k (x i) (p i) b * polyWord k x p (S.erase i) F b

def polyDrive (k : ℤ) (x : Fin n → Site N) (p : Fin n → Label)
    (S : Finset (Fin n)) (F : Field N → ℂ) (b : ℝ) :=
  lawDrive k x p S F b - centerDrive k x p S F b

lemma peel_law (e : i ∉ S) (u₀ : Continuous F) (k : ℤ) (b : ℝ) :
    lawDrive k x p (insert i S) F b =
      lawDrive k x p S (fun U => baseY (x i) (p i) U * F U) b -
        baseMean b k (x i) (p i) * lawDrive k x p S F b := by
  have f₀ : (fun U => baseY (x i) (p i) U * withEnergy F U) =
      withEnergy (fun U => baseY (x i) (p i) U * F U) := by
    funext U
    unfold withEnergy
    ring
  simp only [lawDrive,peel_mean i e u₀,peel_mean i e (attached_cont u₀),f₀]
  ring

lemma peel_centers (e : i ∉ S) (u₀ : Continuous F) (k : ℤ) (b : ℝ) :
    centerDrive k x p (insert i S) F b =
      meanDrive k (x i) (p i) b * polyWord k x p S F b +
        (centerDrive k x p S (fun U => baseY (x i) (p i) U * F U) b -
        baseMean b k (x i) (p i) * centerDrive k x p S F b) := by
  simp only [centerDrive,sum_insert e,erase_insert e,mul_sum,← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun j y => ?_
  have r₀ : j ≠ i := ne_of_mem_of_not_mem y e
  rw [erase_insert_of_ne r₀.symm,peel_mean i (fun h₀ => e (mem_of_mem_erase h₀)) u₀]
  ring

end YMCS.Marked.Shell.LocalPhase
end
