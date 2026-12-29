import CloverShellStationMixed
/-! Installation in an arbitrary history, including histories deeper than the prefix threshold. -/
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

theorem Route.join (route : Route p n F W I J A) (hl : 2 ≤ l.val) (ht : 0 < τ)
    (a : PrefixAt plan₀ ε δ j F) {h : ℕ} (x : 0 < h) (y : Tall h M) (e : δ*F ≤ h)
    (d : j ≤ n) :
    ∃ rule, Joined plan₀ ε j N n M F (A.protectedBy rule F) := by
  induction route generalizing h with
  | bare =>
    have : j = 0 := by omega
    subst j
    exact ⟨core,.stop (.start a.1)⟩
  | @next i N M F s W I J A past c hs clock f ih =>
    rcases lt_or_eq_of_le d with k|rfl
    · obtain ⟨o,z⟩ := side_before l y e
      obtain ⟨rule,r⟩ := ih (prefix_raise a) (Nat.mul_pos l.pos x) o z (by omega)
      have u : F < l.val*F := lt_mul_of_one_lt_left a.1 (by exact_mod_cast (by omega : 1 < l.val))
      refine ⟨rule.swap (own_includes l M F),?_⟩
      rw [Channel.protectedBy,Protection.here,Protection.earlier _ _ u (a.1.trans u),
        Forest.core_window]
      exact .next r hs clock
    obtain ⟨rule,C,R,r⟩ := (past.next c hs clock f).install hl ht a x y e
    exact ⟨rule,.stop r⟩

end MarkFlow

end YMCS.Marked.Shell
end
