import CloverShellTailBack
/-! Three independent tests for failure, an exterior input or a transition to the exterior. The last uses the unrestricted kernel. -/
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

inductive Gate where
  | before | reject | after

def Gate.test (g : Gate) (t : ℝ) (c : Cut l M) {s : ℝ} (hs : 0 ≤ s) :
    Comparison.Test (Torus.Cells.fine l M) :=
  match g with
  | .before => Forest.exterior _ t
  | .reject => c.fail hs
  | .after => Comparison.Test.back (Cut.whole l M) hs (Forest.exterior M t)

theorem Gate.rare (g : Gate) (r : Regime p m₀ ρ) (b : Funded p m₀ ρ F M)
    {X Y : Laws (Torus.Cells.fine l M)}
    (a : Forest.ForwardHistory l τ p.r₀ p.r₀ k n (l.val*F) W X Y)
    (c : Cut l M) {s : ℝ} (hs : 0 ≤ s) (e : s = F/τ) (u : Forest.Forward c p.r₀ p.r₀) :
    (g.test p.r₀ c hs).rare W X (Forest.rejectionRate l (slower l ρ) * (l.val*F)) := by
  cases g with
  | before => exact (b.back r).pass r a
  | reject =>
    obtain ⟨tall,V,size,ok⟩ := b.2.2.1
    have z := ok F le_rfl
    exact smaller_event (z.fail r.two p.small.le a tall size u hs e)
      (mul_le_mul_of_nonneg_right (slow_le l r.saving)
        (mul_nonneg (by positivity) (zero_le_one.trans z.large)))
  | after =>
    have t := b.2.2.2.2 (a.next c hs e u)
    rw [Comparison.Test.rare,Comparison.Test.empty,Comparison.Test.pair] at t
    rw [shift_rate]
    exact t

def Channel.toll (d t : ℝ) (g : Gate) (W : Laws N) : {M : Shape} → Channel N M → ℝ → ℝ
  | _, .stay, _ => 0
  | _, @Channel.step _ l _ _ A c hs, F =>
    A.toll d t g W (l.val*F) +
      Real.exp (d/16*(l.val*F)) * eventCost (g.test t c hs) (A.send W.a)

end MarkFlow

end YMCS.Marked.Shell
end
