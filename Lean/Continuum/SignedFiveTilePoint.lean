import SignedFiveTile
/-! Identify the test on the original periodic field, including the cell translation. -/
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
open Real
variable {i s d g a b u : ℕ} {C δ : ℝ}

variable {n w j : ℕ} {B D H E W t : ℝ} {P Q : Probe → ℕ → ℝ → Prop}
variable {M : Shape} {f : Probe} {σ : Perm} {e : Axis}

variable {ι : Type} {x : ι → Index} {u₀ : ι → Probe}

variable {q : Mesh 1} {c l : ℝ}

open Torus.Vacuum.Forest
variable {w₀ : ι → Index}

def anchorSite (N : Shape) (r : ℕ) (z : Index) := locate N (fun d => (r+1)*z d)

lemma slotted_eq (r : ℕ) (z : Index) (f : Probe) :
    slotted r z (carried 0 f) = carried (fun d => (r+1)*z d) f := by
  simp only [slotted,walk,Unpaired.joined,add_zero]
  congr 1
  funext d
  fin_cases d <;> simp

lemma test_alarm (v : m+1 ≤ radius r) (t : ℝ) (U : Field N) (x : ι → Index) (j : ι) :
    (locatedTests N r x (fun _ => tileProbe N (radius r) m v t) j).w U =
      if slide (anchorSite N (radius r) (x j)) U ∈ alarm N m t then 1 else 0 := by
  change (slotted (radius r) (x j) (tileProbe N (radius r) m v t)).f (input U) = _
  unfold tileProbe
  rw [slotted_eq]
  change (mask ((constant_patch N (radius r)).cut v t) 0).f (Unpaired.travel (fun d => (radius r+1)*x j d) (input U)) = _
  rw [travel_field]
  by_cases h : slide (anchorSite N (radius r) (x j)) U ∈ alarm N m t
  · unfold anchorSite at *
    simp [mask,coord,unpack_input,cutTest,h]
  unfold anchorSite at *
  simp [mask,coord,unpack_input,cutTest,h]

def clean (r m : ℕ) (t : ℝ) (x : ι → Index) (A : Finset ι) (U : Field N) :=
  ∀ j ∈ A, slide (anchorSite N (radius r) (x j)) U ∉ alarm N m t

end YMCS.Marked.Shell.LocalPhase
end
