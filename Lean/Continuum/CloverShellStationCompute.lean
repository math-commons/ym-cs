import CloverShellStationTail
/-! Exact mixed integral of the true admitted marked function with the chosen number of stationary steps. -/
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
open Real
variable {P : ℝ}
variable {rule : Protection}
open Torus.Vacuum.Slice

open Forest (Tall)
variable {r b : ℝ} {hr : 0 ≤ r} {plan₀ : Sequence l τ hr b t}
variable {win : Window l M} {δ : ℝ}

open Angular
variable {Y : Window l M} {s₁ : Layer t} {w : Allowance}
variable {R₀ : Field (Torus.Cells.fine l M) → ℝ} {E₀ : Branch l M β τ R₀}
variable {T₀ B₀ : Field (Torus.Cells.fine l M) → ℂ}

theorem Joined.integrate (a : Joined plan₀ ε j N n M F A) (hl : 32 ≤ l.val)
    (h : (l.val:ℝ) ≤ F) (z : Admitted T) :
    Admitted (A.send T) ∧ ∃ U, MixedRead plan₀ ε j T n M F A U ∧
      ∀ V, 0 < Forest.slack l ((plan₀.book j).q/2) F →
        Small (Forest.slack l ((plan₀.book j).q/2) F) V → A.send T V = U V := by
  have k : 1 < (l.val:ℝ) := by exact_mod_cast (by omega : 1 < l.val)
  induction a with
  | stop p =>
    obtain ⟨q,U,v,w⟩ := p.integrate z
    exact ⟨q,U,.stop v,fun V _ e => w _ (fits_region (small_mono e
      (sub_le_self _ (mul_nonneg zero_le_two (Forest.free_pos l (k.trans_le h)).le))))⟩
  | @next n M F s A past hs clock ih =>
    obtain ⟨p,U,v,w⟩ := ih (h.trans
      (le_mul_of_one_le_left (zero_lt_one.trans (k.trans_le h)).le k.le))
    refine ⟨?_,lowIntegral l s F U,.next v hs clock,?_⟩
    · change Admitted ((coreCut l M F).applyK s (A.send T))
      rw [← Forest.core_window]
      exact (Forest.coreWindow l M F).closed p hs
    intro V b e
    have r : 0 < Forest.slack l ((plan₀.book j).q/2) (l.val*F) := by
      unfold Forest.slack at b ⊢
      linarith only [Forest.free_half hl h,Forest.free_pos l (k.trans_le h),b]
    exact low_value hl h p (fun W => w W r) b s V e

theorem Joined.capture (a : Joined plan₀ ε j N n M F A) (hl : 32 ≤ l.val)
    (h : Entrance l ((plan₀.book j).q/2) F M) (z : Admitted T) :
    ∃ U, MixedRead plan₀ ε j T n M F A U ∧
      MarkFlow.capture A (radius F) T =
        ∫ V in Laws.flatSet M (radius F),
          U (representative (Forest.slack l ((plan₀.book j).q/2) F) V) ∂prior M := by
  obtain ⟨p,U,v,w⟩ := a.integrate hl h.1 z
  refine ⟨U,v,setIntegral_congr_fun (Laws.visible _ _) ?_⟩
  intro V e
  exact (representative_inv p _ V).symm.trans (w _ h.2.1 (h.2.2 V e))

end MarkFlow

end YMCS.Marked.Shell
end
