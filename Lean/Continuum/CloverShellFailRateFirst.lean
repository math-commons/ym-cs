import CloverShellFailRatePass
/-! Uniform estimate for an arbitrary fixed prefix, even for histories of unbounded depth. -/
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

def Suitable (p : Setup l τ k) (m₀ : ℕ+) (ρ F : ℝ) (M : Shape) :=
  Forest.Tall m₀.val M ∧ ∃ V : ℝ, Forest.count M ≤ V*F^3 ∧
    ∀ B ≥ F, Forest.ReturnRange l τ p.r₀ p.r₀ k m₀.val V ρ B

theorem Route.initial (a : Route p n F W I J A) (r : Regime p m₀ ρ) (j : ℕ)
    (t : β = F*(l.val:ℝ)^n) (b : Suitable p m₀ ρ F M)
    (h : Integrable T (prior N)) (v : 0 < C) (d : ∀ U, ‖T U‖ ≤ ‖W.a U‖ * C) :
    A.earlyCost j T ≤ (min n j : ℕ) *
      (Real.exp (-(earlyRate l ρ j * β)) * W.reference * C) := by
  induction a with
  | bare => simp [Channel.earlyCost]
  | @next n N M B s W X Y A prev c hs eq pass ih =>
    obtain ⟨tall,V,size,ok⟩ := b
    have good := ok B le_rfl
    have hb := zero_lt_one.trans_le good.large
    have hu : B ≤ (l.val:ℝ)*B :=
      le_mul_of_one_le_left hb.le (by exact_mod_cast l.pos)
    have su : Suitable p m₀ ρ ((l.val:ℝ)*B) (Torus.Cells.fine l M) := by
      refine ⟨fun i => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        (Forest.tall_prev r.two tall i),V,?_,fun z hz => ok z (hu.trans hz)⟩
      rw [Forest.count_dilation,mul_pow]
      exact (mul_le_mul_of_nonneg_left size (by positivity : (0:ℝ) ≤ (l.val:ℝ)^3)).trans_eq
        (by ring)
    have tt : β = (l.val*B)*(l.val:ℝ)^n := by rw [t,pow_succ]; ring
    have y := ih tt su h d
    rw [Channel.earlyCost,prev.steps]
    by_cases z : n < j
    · rw [if_pos z,min_eq_left (by omega : n+1 ≤ j),Nat.cast_succ,add_mul,one_mul]
      rw [min_eq_left z.le] at y
      exact add_le_add y (next_bound r good prev c hs eq pass tall size h v d z tt)
    rw [if_neg z,add_zero,min_eq_right (by omega : j ≤ n+1)]
    rwa [min_eq_right (by omega : j ≤ n)] at y

end MarkFlow

end YMCS.Marked.Shell
end
