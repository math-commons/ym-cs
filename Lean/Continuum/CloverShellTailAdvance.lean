import CloverShellTailDebit
/-! Propagate the weighted estimate with tests chosen after the schedule has been fixed. -/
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

open Real

def CoversRare (u : Comparison.Budget) (W : Laws N) (I J : Laws M) (B : ℝ) :=
  ∀ f : Comparison.Test M, f.rare W I (u.d*B) →
    Nonempty (Checks W I J f (u.K + u.L*u.v*B) (u.d*B))

lemma smaller_event {X : Laws N} {Z : Laws M} (h : f.rare Z X D) (e : d ≤ D) : f.rare Z X d := by
  have i := exp_le_exp.mpr (neg_le_neg e)
  exact ⟨h.1.trans i,h.2.trans i⟩

lemma Flexible.carry {I J : Laws (Torus.Cells.fine l M)} {s : ℝ}
    (a : Flexible p u₀ n (l.val*B) W I J)
    (v : Comparison.Grid u₀ W I J (l.val*B))
    (c : Cut l M) (h : 0 ≤ s) (eq : s = B/τ) (pass : Forest.Forward c p.r₀ p.r₀)
    (high : u₀.large B) (g : (1+u₀.a)*B ≤ l.val*B) (hl : 4 ≤ l.val)
    (f : u₀.η = u₀.d/4)
    (inc : |log (W.scale J) - log (W.scale (J.out c h))| ≤ u₀.charge B)
    (z : CoversRare u₀ W I J (l.val*B)) :
    Flexible p u₀ (n+1) B W (I.out (Cut.whole l M) h) (J.out c h) := by
  obtain ⟨A,r,a⟩ := a
  refine ⟨_,.next r c h eq pass,fun x t => ?_⟩
  rw [Channel.debit,r.whole,show A.send W.a = J.a from r.fits.2.1] at t
  obtain ⟨y,hy,f,b,rfl⟩ := t
  obtain ⟨q⟩ := z f b
  have four : 4*B ≤ (l.val:ℝ)*B :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hl) high.1.le
  exact weighted_advance u₀ (Laws.scale_pos v.positive _) (Laws.scale_pos v.positive _)
    high g four ‹u₀.η = u₀.d/4› inc (a y hy) (q.pay v.good v.positive v.physical.run v.large.1)

end MarkFlow

end YMCS.Marked.Shell
end
