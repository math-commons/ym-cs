import CloverShellAcceptedReadout
/-! At every depth on the same volume window, a single channel approximates all continuous insertions by retaining signed tail corrections. -/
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

def Accurate (p : Setup l τ k) (ρ F : ℝ) (q : Mesh 1) (A : Channel q.sides M) :=
  ∀ T, Continuous T →
    ‖expectation (beta 1 q.a) k T - correctedRead p ρ F q A T‖ ≤ stopLoss l ρ F

lemma install_accurate (q : Mesh 1) (e : q.sides = N) (f : beta 1 q.a = β)
    (t : beta 1 q.a = F*l.val^n) (b : Suitable p m₀ ρ F M)
    (h : Covered p ρ n F (Laws.start N β k) J) :
    ∃ C : Channel q.sides M, Eligible p m₀ ρ n F q J C ∧
      Guarded p ρ F (initLaw q k) J C ∧ Accurate p ρ F q C := by
  subst N β
  obtain ⟨I,C,z,g⟩ := h
  exact ⟨C,⟨t,b,I,z⟩,g,fun _ a => g.accuracy z.fits.2.1 a⟩

theorem Regime.signed_install (r : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀) :
    ∃ V, 0 < V ∧ ∀ L ∈ sizes, boxRatio L < V →
      ∀ᶠ o : Mesh 1 in approach thermalNode L, ∀ n q, Refines l n o q →
        ∃ (J : Laws o.sides) (C : Channel q.sides o.sides),
          Eligible p m₀ ρ n (beta 1 o.a) q J C ∧
          Guarded p ρ (beta 1 o.a) (initLaw q k) J C ∧ Accurate p ρ (beta 1 o.a) q C := by
  obtain ⟨V,u,z⟩ := r.recover_path tr
  refine ⟨V,u,fun L w v => ?_⟩
  have x : Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L)
      (approach thermalNode L) := tendsto_id
  obtain ⟨δ,j,y⟩ := floor_limit w x
  filter_upwards [y,(ratio_limit x).eventually (gt_mem_nhds v),
    (large_beta (spacing L)).eventually (z δ j),r.funded w] with o i a h b n q g
  have s : WindowSize δ V (beta 1 o.a) o.sides :=
    ⟨i,(div_le_iff₀ (pow_pos (beta_pos o) _)).mp a.le⟩
  obtain ⟨J,_,_,_,t⟩ := h _ s n
  exact ⟨J,install_accurate q g.sides g.temp g.temp b.2.2.1 t⟩

end MarkFlow

end YMCS.Marked.Shell
end
