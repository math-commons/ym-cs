import CloverShellTailPath
/-! The exterior guard is valid on every finer grid of the given parent, with no reselection of the law. -/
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

lemma Funded.back (x : Funded p m₀ ρ F M) (r : Regime p m₀ ρ) :
    Funded p m₀ ρ (l.val*F) (Torus.Cells.fine l M) := by
  obtain ⟨high,f,b,u,_⟩ := x
  have e := b.back r
  obtain ⟨tall,V,size,ok⟩ := b
  have a := ok F le_rfl
  have h := zero_lt_one.trans_le a.large
  have w : F ≤ (l.val:ℝ)*F := le_mul_of_one_le_left h.le (by exact_mod_cast l.pos)
  have v := r.saving
  have y : 0 ≤ Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  refine ⟨fun i => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
    (Forest.tall_prev r.two high i),f.trans w,e,u.trans (mul_le_mul_of_nonneg_left w y),?_⟩
  intro n N W I J chain
  have v₁ := Forest.tall_prev r.two tall
  have faces := (a.round n chain (fun i =>
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (v₁ i))).2 v₁
  obtain ⟨g,w,_⟩ := chain.original
  refine faces.all (whole_good chain.process g) w p.small.le ?_
  refine le_trans ?_ ((a.step M).trans (a.pay M size))
  exact (le_add_of_nonneg_right (by
    have cg := Forest.count_pos M
    have tg := Torus.Vacuum.Slice.normal_pos (F/τ/2)
    have sg := Torus.Vacuum.Slice.normal_pos (F/τ)
    unfold Forest.noiseCost
    positivity)).trans
    (le_add_of_nonneg_left (Real.exp_pos _).le)

lemma Funded.pass (x : Funded p m₀ ρ F M) (r : Regime p m₀ ρ)
    (h : Forest.ForwardHistory l τ p.r₀ p.r₀ k n F W I J) :
    (Forest.exterior M p.r₀).rare W I (Forest.rejectionRate l (slower l ρ) * F) :=
  smaller_event (x.2.2.2.2 h)
    (mul_le_mul_of_nonneg_right (slow_le l r.saving)
      (zero_le_one.trans (p.large.trans x.2.1)))

end MarkFlow

end YMCS.Marked.Shell
end
