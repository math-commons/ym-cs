import CloverShellVisibleMoment
/-! The best translated-window price is attained and includes both the one-observation estimate and the full-volume estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum.Forest
variable {f h D : Field N → ℂ} {S T : Set (Site N)} {B C : ℝ}
variable {u v x : Site N} {L : Period} {o : Mesh 1}
variable {A D₀ : Finset (Site N)}
variable {P Q W J : Finset (Site N)} {z : Site N} {m d : ℕ}

def choices (N : Shape) := univ.filter (fun P : Finset (Site N) => P.Nonempty)

lemma choices_ne (N : Shape) : (choices N).Nonempty :=
  ⟨univ,mem_filter.mpr ⟨mem_univ _,univ_nonempty⟩⟩

def best (W P : Finset (Site N)) (β : ℝ) (k : ℤ) :=
  (choices N).inf' (choices_ne N) (fun A => patchCost A W P β k)

lemma best_eq (W P : Finset (Site N)) (β : ℝ) (k : ℤ) :
    ∃ A : Finset (Site N), A.Nonempty ∧ best W P β k = patchCost A W P β k := by
  obtain ⟨A,h,e⟩ := exists_mem_eq_inf' (choices_ne N) (fun A => patchCost A W P β k)
  exact ⟨A,(mem_filter.mp h).2,e⟩

lemma best_le (q : A.Nonempty) (W P : Finset (Site N)) (β : ℝ) (k : ℤ) :
    best W P β k ≤ patchCost A W P β k :=
  inf'_le (fun J => patchCost J W P β k) (mem_filter.mpr ⟨mem_univ _,q⟩)

lemma best_nn (W P : Finset (Site N)) (β : ℝ) (k : ℤ) : 0 ≤ best W P β k := by
  obtain ⟨A,_,e⟩ := best_eq W P β k
  rw [e]
  exact priceAt_nn _ _ _ _ _

theorem best_bound (g : 0 ≤ β) (k : ℤ) (b : Continuous f)
    (W : Finset (Site N)) (d : confined P f) (z : power β f ≤ C) :
    ‖residue W β k f‖^2 ≤ best W P β k * C := by
  obtain ⟨A,h,e⟩ := best_eq W P β k
  rw [e]
  exact patch_bound g k b h W d z

end YMCS.Marked.Shell
end
