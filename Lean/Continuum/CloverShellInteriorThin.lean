import CloverShellInteriorExponent
/-! A single cutoff works for the exterior event at all larger couplings and all depths of both unrestricted positive laws. -/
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

def Thin (p : Setup l τ k) (m₀ : ℕ+) (P V F : ℝ) :=
  1 < F ∧ ∀ S ≥ F, ∀ B ≥ S, ∀ {n : ℕ} {N M : Shape} {W : Laws N} {I J : Laws M},
    Forest.ForwardHistory l τ p.r₀ p.r₀ k n B W I J → Forest.Tall (2*m₀.val) M →
    Forest.count M ≤ V*B^3 → (Forest.exterior M (radius S)).rare W I (P * log B)

theorem FaceRange.thin (r : Regime p m₀ ρ) (x : FaceRange p m₀ ρ) (d : 0 < P) (V : ℝ) :
    ∀ᶠ F : ℝ in atTop, Thin p m₀ P V F := by
  obtain ⟨A,u⟩ := x
  obtain ⟨b,hb⟩ := eventually_atTop.mp (u.and ((pay_slope A d r.saving).and
    ((eventually_ge_atTop (3*V)).and (log_window p.power (by positivity : 0 < P+12)))))
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop b] with F h i
  refine ⟨h,?_⟩
  intro S hs B g n N M W I J v t size
  obtain ⟨x,⟨a,c,e⟩,u,_⟩ := hb B (i.trans (hs.trans g))
  obtain ⟨j,k⟩ := (hb S (i.trans hs)).2.2.2
  have f := x _ _ a c (k B g) e v t
  rw [div_mul_cancel₀ _ (j.trans_le g).ne'] at f
  obtain ⟨z,w,_⟩ := v.original
  exact f.all (whole_good v.process z) w (radius_nn j)
    (pay_volume (h.le.trans (hs.trans g)) u size)

end MarkFlow

end YMCS.Marked.Shell
end
