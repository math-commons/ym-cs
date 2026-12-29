import CloverShellFailRateAbsorb
/-! The common old counterterm cancels exactly in the conditional difference on the flat set of positive retained density. -/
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

lemma Active.translate (a : Active p A β J) (h : Continuous T) (z : ℂ)
    {U : Field M} (g : U ∈ Laws.flatSet M p.r₀) :
    conditional A β k (fun V => T V - z) U = conditional A β k T U - z := by
  simp only [conditional,mul_sub]
  rw [A.linear (inserted_int β k h) (density_integrable β k) z,
    sub_div,a.carried,mul_div_cancel_left₀ _ (a.live _ g)]

lemma Chosen.cancel (c : Chosen p m₀ ρ n m F q s A₁ A₂ J I ε)
    (h : Continuous T₁) (w : Continuous T₂) (z : ℂ)
    {U : Field M} (g : U ∈ Laws.flatSet M p.r₀) :
    conditional A₂ (beta 1 s.a) k (fun V => T₂ V - z) U -
        conditional A₁ (beta 1 q.a) k (fun V => T₁ V - z) U =
      conditional A₂ (beta 1 s.a) k T₂ U - conditional A₁ (beta 1 q.a) k T₁ U := by
  rw [c.old.translate h z g,c.fresh.translate w z g,sub_sub_sub_cancel_right]

end MarkFlow

end YMCS.Marked.Shell
end
