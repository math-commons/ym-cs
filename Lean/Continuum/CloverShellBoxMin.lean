import CloverShellBoxRate
/-! Choose between the local marginal bound and the global volume bound at each pair of radii. -/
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
variable {c : Fin n → Site N} {r s : ℕ} {y : Site N} {b e : Axis → ℤ}

def boxPrice (c : Fin n → Site N) (r s : ℕ) (β : ℝ) (k : ℤ) :=
  min (nearCost c r s β k) (globalCost N n r β k)

theorem best_box (g : 0 ≤ β) (k : ℤ) (c : Fin n → Site N) (r : ℕ) (t : Tall (2*s+1) N) :
    best (patchList r c) (printSet c) β k ≤ boxPrice c r s β k :=
  le_min (best_near g k c r t) (best_far g k c r)

lemma patch_single (x : Site N) (r : ℕ) :
    patchList r (fun _ : Fin 1 => x) = patchBox r x := by
  ext y
  simp [list_mem]

lemma print_single (x : Site N) :
    printSet (fun _ : Fin 1 => x) = footprint x := by
  ext y
  simp [printSet]

theorem best_single (g : 0 ≤ β) (k : ℤ) (x : Site N) (r : ℕ) (t : Tall (2*s+1) N) :
    best (patchBox r x) (footprint x) β k ≤ boxPrice (fun _ : Fin 1 => x) r s β k := by
  have h := best_box g k (fun _ : Fin 1 => x) r t
  rwa [patch_single,print_single] at h

end YMCS.Marked.Shell
end
