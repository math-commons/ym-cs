import CloverShellAcceptedPath
/-! Transfer a weighted path to a mesh, preserving the actual cut functions. -/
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

theorem covered_active (s : SectionOn p M) (r : ReadAt p γ D M F n J)
    (g : Covered p ρ n F (Combined.Axial.source l k M F n) J) (a : Anchor p J (anchoredLog p J)) :
    ∃ A : Channel (inputGrid l n M) M, Active p A (F*l.val^n) J ∧
      Guarded p ρ F (Combined.Axial.source l k M F n) J A ∧
      ∃ I, Route p n F (Combined.Axial.source l k M F n) I J A := by
  obtain ⟨I,A,c,z⟩ := g
  refine ⟨A,⟨c.fits.2.1,a.2.2.1,fun U h => ?_⟩,z,I,c⟩
  obtain ⟨u,g,e⟩ := s.has h
  have d := r.inside (show Forest.flat p.r₀ U from h) e
  rw [reducedAt,Set.indicator_of_mem h,a.2.2.2 u,mul_div_cancel_left₀ _ a.2.2.1] at d
  intro f
  rw [f,zero_div] at d
  exact Complex.exp_ne_zero _ d.symm

lemma fit_covered (q : Mesh 1) (e : q.sides = N) (f : beta 1 q.a = β)
    (t : beta 1 q.a = F*l.val^n) (b : Suitable p m₀ ρ F M)
    (h : ∃ A : Channel N M, Active p A β J ∧
      Guarded p ρ F (Laws.start N β k) J A ∧ ∃ I, Route p n F (Laws.start N β k) I J A) :
    ∃ C : Channel q.sides M, Active p C (beta 1 q.a) J ∧ Eligible p m₀ ρ n F q J C ∧
      Guarded p ρ F (initLaw q k) J C := by
  subst N β
  obtain ⟨C,m,z,v⟩ := h
  exact ⟨C,m,⟨t,b,v⟩,z⟩
end MarkFlow

end YMCS.Marked.Shell
end
