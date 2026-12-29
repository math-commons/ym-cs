import CloverShellTailQuadratic
/-! Permit one arbitrary rare test at every incoming grid of the same history. -/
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
variable {Y : Field N → ℂ} {f : Comparison.Test N}

def Channel.wholeLaw (W : Laws N) : {M : Shape} → Channel N M → Laws M
  | _, .stay => W
  | _, @Channel.step _ l M _ A _ h => (A.wholeLaw W).out (Cut.whole l M) h

lemma Route.whole (r : Route p n F W I J A) : A.wholeLaw W = I := by
  induction r with
  | bare => rfl
  | next _ _ _ _ _ ih => rw [Channel.wholeLaw,ih]

def Channel.debit (d : ℝ) (W : Laws N) : {M : Shape} → Channel N M → ℝ → ℝ → Prop
  | _, .stay, _, x => x = 0
  | _, @Channel.step _ l M _ A _ _, B, x =>
    ∃ y, A.debit d W (l.val*B) y ∧
      ∃ f : Comparison.Test (Torus.Cells.fine l M), f.rare W (A.wholeLaw W) (d*(l.val*B)) ∧
        x = y + Real.exp (d/16*(l.val*B)) * eventCost f (A.send W.a)

def Flexible (p : Setup l τ k) (u : Comparison.Budget)
    (n : ℕ) (F : ℝ) (W : Laws N) (I J : Laws M) :=
  ∃ A : Channel N M, Route p n F W I J A ∧
    ∀ x, A.debit u.d W F x → x ≤ W.scale J * Real.exp (u.cap F)

end MarkFlow

end YMCS.Marked.Shell
end
