import SignedFiveSparseMeasured
/-! Keep the sum of local energy thresholds through arbitrary translations. -/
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

def Charged (n : ℕ) (t : ℝ) (F : Field N → ℂ) :=
  ∃ (x : Fin n → Site N) (A : Fin n → Field N → ℂ) (u : Fin n → ℝ),
    (∀ i, Box 7 (A i)) ∧ (∀ i, 0 ≤ u i) ∧ (∀ i, Rare 6 (u i) (A i)) ∧
      t = ∑ i, u i ∧ F = scatter x A

lemma LocalWord.charged (a : LocalWord n F) : Charged n 0 F := by
  obtain ⟨x,A,h₀,e⟩ := a
  exact ⟨x,A,fun _ => 0,h₀,fun _ => le_rfl,fun _ U _ => cost_pos _ U,by simp,e⟩

lemma Charged.word (a : Charged n t F) : LocalWord n F := by
  obtain ⟨x,A,_,b,_,_,_,e⟩ := a
  exact ⟨x,A,b,e⟩

lemma Charged.insert (a : Charged n t F) (z : Site N) (b : Box 7 G)
    (p₀ : 0 ≤ v) (c₀ : Rare 6 v G) :
    Charged (n+1) (v+t) (fun U => G (slide (z-pivot N) U) * F U) := by
  obtain ⟨x,A,u,h₀,g,s₀,rfl,rfl⟩ := a
  refine ⟨Fin.cons z x,Fin.cons G A,Fin.cons v u,?_,?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact b
    | succ i => simpa using h₀ i
  · intro i
    cases i using Fin.cases with
    | zero => exact p₀
    | succ i => simpa using g i
  · intro i
    cases i using Fin.cases with
    | zero => exact c₀
    | succ i => simpa using s₀ i
  · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
  funext U
  simp only [scatter,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]

lemma Charged.pad (a : Charged n t F) (h₀ : n ≤ m) : Charged m t F := by
  induction h₀ with
  | refl => exact a
  | step _ ih =>
    simpa only [zero_add,one_mul] using
      ih.insert 0 (unit_box _) le_rfl (fun U _ => cost_pos _ U)

lemma Charged.price (a : Charged n t F) (p₀ : Products β k N d B) (w : n ≤ d) :
    ‖Torus.expectation β k F‖ ≤ jointPrice d B β t := by
  obtain ⟨x,A,u,b,g,l,rfl,rfl⟩ := a.pad w
  exact p₀ x A b u g l

end YMCS.Marked.Shell.LocalPhase
end
