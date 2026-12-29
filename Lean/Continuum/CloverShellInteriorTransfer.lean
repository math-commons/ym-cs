import CloverShellInteriorClover
/-! The chart comparison holds simultaneously for every invariant continuous insertion and every extension of its small-link values. -/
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

def Matches (H H₁ : Reading) (q : Mesh 1) (t : ℝ) :=
  ∀ T Y : Field q.sides → ℂ, invariantTest T → (∀ U, Small t U → T U = Y U) → H q T = H₁ q Y

lemma match_chart (hl : 32 ≤ l.val) (z : ∃ A, Available p m₀ ρ θ q A)
    (e : Entrance l t (beta 1 (parentAt l θ q).a) (parentAt l θ q).sides) :
    Matches (coreRatio core p m₀ ρ θ) (chartRatio t p m₀ ρ θ) q t := by
  obtain ⟨J,b⟩ := z.choose_spec.2
  obtain ⟨I,r⟩ := b.linked
  intro T Y h a
  have w := (invariant_one q.sides).insert (beta 1 q.a) k
  simp only [mul_one] at w
  have v := r.chart_capture hl e (h.insert (beta 1 q.a) k)
    (Y:=fun U => density (beta 1 q.a) k U * Y U) (fun U g => by rw [a _ g])
  have u := r.chart_capture hl e w (Y:=density (beta 1 q.a) k) (fun _ _ => rfl)
  rw [core_value core z,chartRatio,dif_pos z,v,u]

lemma matches_event (r : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀) (h : 0 < t)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) :
    ∀ᶠ i in G, Matches (coreRatio core p m₀ ρ θ) (chartRatio t p m₀ ρ θ) (Q i) t := by
  have y := parent_limit r.two a c w x d
  filter_upwards [available r tr a c w x d,y.eventually (entrance_approach l h w)]
    with i z u using match_chart r.base z u

end MarkFlow

end YMCS.Marked.Shell
end
