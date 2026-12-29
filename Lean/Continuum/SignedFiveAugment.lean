import SignedFiveJoinProd
/-! Apply the partial-site bound to a product with two independently chosen supports. -/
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
variable {ι : Type}  {w s d y a b n j : ℕ}
variable {x : ι → Index} {u : ι → Probe} {q : Mesh 1}

variable {f : Probe} {t c l : ℝ} {i : ℕ}

variable {S : Finset (Site N)} {u₁ : Site N → Probe}

open MarkFlow
variable {δ : ℝ}

open Torus.Vacuum.Forest

variable {R E A B : Finset (Site N)}

lemma augment (p : Fund k q) (d₀ : Affordable k q)
    (e : Echoes k l c (w*(m+1)) (j+3*m+1+1) q)
    (y : 0 < w) (a : 4*(w*(m+1)*d) ≤ lengthT q) : Augmented q k w j d m l c := by
  intro u v t g z E b h S r₀ s
  obtain ⟨b₀,y₀⟩ := union_quantity b r₀
  have z₀ := fun i (_ : i ∈ S) => z i
  have l₀ : 4*(w*(S ∪ E).card) ≤ lengthT q := by
    rw [Nat.mul_assoc w] at a
    exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (y₀.trans (Nat.mul_le_mul_left _ s)))) a
  have u₀ := partial_sites p d₀ e y g S (S ∪ E) (jointSite S E u v)
    (fun i _ => joint_local z₀ h i) (joint_signal z₀ h) b₀ l₀ subset_union_left r₀
  simpa only [joint_prod] using u₀

end YMCS.Marked.Shell.LocalPhase
end
