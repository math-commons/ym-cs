import SignedFiveFilteredLaw
/-! A reusable criterion on products of seven-site test functions. -/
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


variable {n j : ℕ} {v u B C l c t : ℝ} {q : Mesh 1}
variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}
variable {J : (Field N → ℂ) → ℂ}

open MarkFlow Torus.Vacuum.Forest
variable {M : Shape} {o : ℕ+} {τ θ : ℝ}
variable {X : Comparison.Test N}

abbrev Selection := ∀ q : Mesh 1, Comparison.Test q.sides

def Retains (k : ℤ) (q : Mesh 1) (X : Comparison.Test q.sides) (n j : ℕ) :=
  ∀ (x : Fin n → Site q.sides) (A : Fin n → Field q.sides → ℂ), (∀ i, Box 7 (A i)) →
    ‖weigh (beta 1 q.a) k X.rest (scatter x A)‖ ≤ q.a^(j+1)

def Reliable (k : ℤ) (R : Selection) :=
  ∀ L ∈ sizes, ∀ n j : ℕ, ∀ᶠ q in approach thermalNode L, Retains k q (R q) n j

lemma Retains.mass {X : Comparison.Test q.sides} (v : Retains k q X n j) :
    ‖1-weighedZ (beta 1 q.a) k X‖ ≤ q.a^(j+1) := by
  have e : Torus.expectation (beta 1 q.a) k (fun _ : Field q.sides => 1) = 1 := by
    simp only [Torus.expectation,mul_one]
    exact div_self (grid_nz k q)
  have b : scatter (fun _ : Fin n => (0:Site q.sides)) (fun _ _ => 1) = fun _ => 1 :=
    by funext U; simp [scatter]
  have z := v (fun _ => 0) (fun _ _ => 1) (fun _ => unit_box _)
  rw [b] at z
  rw [← e,weighedZ,weigh_split _ _ _ measurable_const (fun _ => (norm_one).le)]
  exact z

lemma Reliable.live {R : Selection} (a : Reliable k R) (h : L ∈ sizes) :
    ∀ᶠ q in approach thermalNode L, 1/2 ≤ ‖weighedZ (beta 1 q.a) k (R q)‖ := by
  filter_upwards [a L h 0 0,(spacing L).eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<1/2))] with q v b
  exact ratio_half (v.mass.trans (by simpa using b.le))

end YMCS.Marked.Shell.LocalPhase
end
