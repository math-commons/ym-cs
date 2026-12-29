import CloverShellFailRateCap
/-! Install a guided history as a concrete channel for the original signed mesh and certify its rejection range. -/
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
open YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ}

theorem guided_active (s : SectionOn p M) (r : ReadAt p γ D M F n J)
    (g : Guided p n F J) (a : Anchor p J (anchoredLog p J)) :
    ∃ A : Channel (inputGrid l n M) M, Active p A (F*l.val^n) J ∧
      ∃ I, Route p n F (Combined.Axial.source l k M F n) I J A := by
  obtain ⟨I,b⟩ := g
  obtain ⟨A,c⟩ := lift_history (p:=p) b
  refine ⟨A,⟨c.fits.2.1,a.2.2.1,fun U h => ?_⟩,I,c⟩
  obtain ⟨u,g,e⟩ := s.has h
  have d := r.inside (show Forest.flat p.r₀ U from h) e
  rw [reducedAt,Set.indicator_of_mem h,a.2.2.2 u,mul_div_cancel_left₀ _ a.2.2.1] at d
  intro f
  rw [f,zero_div] at d
  exact Complex.exp_ne_zero _ d.symm

lemma fit_route (q : Mesh 1) (e : q.sides = N) (f : beta 1 q.a = β)
    (t : beta 1 q.a = F*l.val^n) (b : Suitable p m₀ ρ F M)
    (h : ∃ A : Channel N M, Active p A β J ∧ ∃ I, Route p n F (Laws.start N β k) I J A) :
    ∃ C : Channel q.sides M, Active p C (beta 1 q.a) J ∧ Eligible p m₀ ρ n F q J C := by
  subst N β
  obtain ⟨C,m,v⟩ := h
  exact ⟨C,m,t,b,v⟩

lemma Regime.suitable (r : Regime p m₀ ρ) (h : 0 < a) (v : 0 < V) :
    ∀ᶠ F : ℝ in atTop, ∀ M, WindowSize a V F M →
      Forest.Tall p.m M ∧ Suitable p m₀ ρ F M := by
  obtain ⟨B,y⟩ := eventually_atTop.1 (r.range.2 V v)
  filter_upwards [eventually_ge_atTop B,higher p.m h,higher m₀.val h] with F f u z M s
  exact ⟨fun i => by exact_mod_cast u.trans (s.1 i),
    fun i => by exact_mod_cast z.trans (s.1 i),V,s.2,fun C c => y C (f.trans c)⟩

end MarkFlow

end YMCS.Marked.Shell
end
