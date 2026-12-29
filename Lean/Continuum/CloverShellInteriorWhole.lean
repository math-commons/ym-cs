import CloverShellTailMoment
/-! The original trial cuts may all be replaced by whole transitions while keeping the flat masks. This preserves eligibility at the same depth and heat times. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}
variable {ι : Type*} {G : Filter ι} {Q R₂ : ι → Mesh 1}
variable {m₀ : ℕ+} {B C E K₀ σ D₀ V ρ : ℝ}
open Torus.ObservationGrid (Recipe)
variable {Z₁ Z₂ : ℂ} {j : ℕ} {s : Mesh 1}
variable {A₁ : Channel q.sides M} {A₂ : Channel s.sides M}
variable {T₁ : Field q.sides → ℂ} {T₂ : Field s.sides → ℂ}
variable {d : ℝ} {u₀ : Comparison.Budget}
variable {θ : ℝ} {o : Mesh 1}
variable {H₀ : ℕ} {P₀ : ℝ}
variable {p₀ : Setup l τ 0} {X : Samples n}

def Channel.clear : {M : Shape} → Channel N M → Channel N M
  | _, .stay => .stay
  | _, @Channel.step _ l M _ A _ h => .step A.clear (Cut.whole l M) h

lemma Route.clear (a : Route p n F W I J A) : Route p n F W I I A.clear := by
  induction a with
  | bare => exact .bare _ _
  | @next n N M B s W X Y A _ c hs eq _ ih =>
    exact .next ih (Cut.whole l M) hs eq (fun _ _ _ _ => rfl)

lemma Eligible.clear (a : Eligible p m₀ ρ n F q J A₁) :
    ∃ I, Eligible p m₀ ρ n F q I A₁.clear := by
  obtain ⟨I,z⟩ := a.linked
  exact ⟨I,a.temp,a.suitable,I,z.clear⟩

lemma Available.clear {A₁ : Channel q.sides (parentAt l θ q).sides} (a : Available p m₀ ρ θ q A₁)
    (r : Regime p m₀ ρ) (b : Funded p m₀ ρ (beta 1 (parentAt l θ q).a) (parentAt l θ q).sides) :
    Available p m₀ ρ θ q A₁.clear := by
  obtain ⟨_,e⟩ := a.2
  obtain ⟨I,y⟩ := e.clear
  exact ⟨b.eligible r y,I,y⟩

end MarkFlow

end YMCS.Marked.Shell
end
