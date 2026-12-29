import SequencePhase
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ObservationGrid
noncomputable section
open Refinements
variable {l : ℕ+} {R g b s : ℝ} {k : ℤ} {L : Period}

open Vacuum.Slice.Continuation.Combined.Axial
open RegularCover
variable {τ γ D D' V d : ℝ} {H : ℝ → ℝ} {p : Setup l τ k}

variable {a : ℕ → ℝ} {φ : ℕ → ℕ} {B : ℝ} {u : ℕ → ℝ} {n : ℕ → ℕ}

def Calendar (l : ℕ+) (a : ℕ → ℝ) (g : ℝ) (u : ℕ → ℝ) (n : ℕ → ℕ) (B : ℝ) :=
  0 < B ∧ Tendsto u atTop (𝓝 B) ∧ Tendsto n atTop atTop ∧
    ∀ i, 4/(a i*g) = u i*(l.val:ℝ)^(n i)

lemma Calendar.comp (c : Calendar l a g u n B) (m : StrictMono φ) :
    Calendar l (a ∘ φ) g (u ∘ φ) (n ∘ φ) B :=
  ⟨c.1,c.2.1.comp m.tendsto_atTop,c.2.2.1.comp m.tendsto_atTop,fun i => c.2.2.2 (φ i)⟩

lemma calendar (hl : 2 ≤ l.val) (q : 0 < g) (v : Tendsto a atTop (𝓝[>] 0))
    (t : ∀ i, 0 < a i) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → ℝ) (n : ℕ → ℕ) (B : ℝ), StrictMono φ ∧ Calendar l (a ∘ φ) g u n B := by
  obtain ⟨φ,b,h,u,w⟩ := take_phase hl v
  refine ⟨φ,fun i => 4*exp (factor l (a (φ i)))/g,_,_,h,?_,
    (w.rexp.const_mul 4).div_const g,u,?_⟩
  · positivity
  intro i
  have p := t (φ i)
  simp only [factor,Function.comp_apply,show ∀ x y : ℝ, -x-y = -(x+y) by intros; ring]
  rw [exp_neg,exp_add,exp_log p,exp_nat_mul,exp_log (by positivity)]
  field_simp

end
end YMCS.Torus.ObservationGrid
