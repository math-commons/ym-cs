import CloverShellInteriorLocal
/-! A terminal representative for each flat field suffices for every possible fine history, with no gauge choice in the outer Haar measure. -/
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

def representative (q : ℝ) (V : Field M) :=
  if h : ∃ g : Frames M, Small q (rotate g V) then rotate h.choose V else V

lemma representative_inv (h : Admitted T) (q : ℝ) (V : Field N) :
    T (representative q V) = T V := by
  unfold representative
  split
  · exact h.inv _ _
  rfl

def Entrance (l : ℕ+) (t B : ℝ) (M : Shape) :=
  (l.val:ℝ) ≤ B ∧ 0 < Forest.slack l t B ∧ ∀ V ∈ Laws.flatSet M (radius B),
    Small (Forest.slack l t B) (representative (Forest.slack l t B) V)

lemma entrance_approach (l : ℕ+) (h : 0 < t) (w : L ∈ sizes) :
    ∀ᶠ q : Mesh 1 in approach thermalNode L, Entrance l t (beta 1 q.a) q.sides := by
  obtain ⟨m,d,j,k⟩ := GaugeCover.input (t/2) (half_pos h)
  have b := large_beta (spacing L)
  filter_upwards [tall_approach w m,b.eventually (eventually_ge_atTop (l.val:ℝ)),
    b.eventually (radius_zero.eventually (gt_mem_nhds j)),
    b.eventually ((Forest.relative_limit l).eventually (gt_mem_nhds (by positivity : 0 < t/4)))]
    with q a u v s
  have e : t/2 ≤ Forest.slack l t (beta 1 q.a) := by unfold Forest.slack; linarith only [s]
  refine ⟨u,(half_pos h).trans_le e,fun V f => ?_⟩
  have r : Forest.flat (radius (beta 1 q.a)) V := f
  obtain ⟨g,z⟩ := k _ a V (fun x i l => (r x i l).trans v.le)
  have choice : ∃ g : Frames q.sides, Small (Forest.slack l t (beta 1 q.a)) (rotate g V) :=
    ⟨g,small_mono z e⟩
  rw [representative,dif_pos choice]
  exact choice.choose_spec

end MarkFlow

end YMCS.Marked.Shell
end
