import SignedFiveWilsonProbe
/-! Products of translated unit-box probes are closed under energy insertions. -/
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

variable {x : Fin n → Site N} {A : Fin n → Field N → ℂ}

def LocalWord (n : ℕ) (F : Field N → ℂ) :=
  ∃ (x : Fin n → Site N) (A : Fin n → Field N → ℂ), (∀ i, Box 7 (A i)) ∧ F = scatter x A

lemma word_empty (N : Shape) : LocalWord 0 (fun _ : Field N => 1) :=
  ⟨fun _ => 0,fun _ _ => 1,fun _ => unit_box _,by funext U; simp [scatter]⟩

lemma LocalWord.meas (a : LocalWord n F) : Measurable F := by
  obtain ⟨x,A,b,rfl⟩ := a
  exact scatter_meas fun i => (b i).meas

lemma LocalWord.small (a : LocalWord n F) (U : Field N) : ‖F U‖ ≤ 1 := by
  obtain ⟨x,A,b,rfl⟩ := a
  exact scatter_small (fun i => (b i).small) U

lemma LocalWord.insert (a : LocalWord n F) (x : Site N) (b : Box 7 G) :
    LocalWord (n+1) (fun U => G (slide (x-pivot N) U) * F U) := by
  obtain ⟨y,A,g,rfl⟩ := a
  refine ⟨Fin.cons x y,Fin.cons G A,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact b
    | succ i => simpa using g i
  funext U
  simp only [scatter,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

lemma LocalWord.charge (a : LocalWord n F) (x : Site N) :
    LocalWord (n+1) (fun U => siteEnergy x U * F U) := by
  have h := a.insert (x+pivot N) (site_energy_box N)
  simp_rw [show ∀ U, siteEnergy 0 (slide (x+pivot N-pivot N) U) = siteEnergy x U from
    congrFun (site_energy_shift x)] at h
  exact h

end YMCS.Marked.Shell.LocalPhase
end
