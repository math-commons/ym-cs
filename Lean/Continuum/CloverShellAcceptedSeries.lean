import CloverShellAcceptedDecay
/-! Charge the accepted signed density at exactly the input of each cut. Keep the excess of the propagated marked density separately. -/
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

def excessCost (f : Comparison.Test M) (K : ℝ) (Y S : Field M → ℂ) :=
  ∫ U, max (‖S U‖ - K * ‖Y U‖) 0 * f.w U ∂prior M

def Channel.charged (d : ℝ) (W : Laws N) : {M : Shape} → Channel N M → ℝ → ℝ
  | _, .stay, _ => 0
  | _, @Channel.step _ l _ _ A c hs, F =>
    A.charged d W (l.val*F) +
      Real.exp (d/16*(l.val*F)) * eventCost (c.fail hs) (A.send W.a)

def Channel.over (d : ℝ) (W : Laws N) (T : Field N → ℂ) :
    {M : Shape} → Channel N M → ℝ → ℝ
  | _, .stay, _ => 0
  | _, @Channel.step _ l _ _ A c hs, F =>
    A.over d W T (l.val*F) +
      excessCost (c.fail hs) (Real.exp (d/16*(l.val*F))) (A.send W.a) (A.send T)

lemma Channel.split_step (A : Channel N M) (W : Laws N) (f : Comparison.Test M)
    (K : ℝ) (h : Integrable T (prior N)) :
    eventCost f (A.send T) ≤ K * eventCost f (A.send W.a) +
      excessCost f K (A.send W.a) (A.send T) := by
  obtain ⟨_,J,_,_,a,_⟩ := A.evolve W
  rw [show A.send W.a = J.a from a]
  exact excess_split J f K (A.send_int h)

theorem Channel.overflow (A : Channel N M) (W : Laws N) (d F : ℝ)
    (h : Integrable T (prior N)) :
    A.failures T ≤ A.charged d W F + A.over d W T F := by
  induction A generalizing F with
  | stay => simp [Channel.failures,Channel.charged,Channel.over]
  | @step l M s before c hs ih =>
    rw [Channel.failures,Channel.charged,Channel.over,add_add_add_comm]
    exact add_le_add (ih _) (before.split_step W _ _ h)

end MarkFlow

end YMCS.Marked.Shell
end
