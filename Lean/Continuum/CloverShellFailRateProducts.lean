import CloverShellFailRateDiagonal
/-! Every fixed arity. All centered label words and sites use the same two chosen histories as the diagonal estimate. -/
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

def productResidual (p : Setup l τ k) (j : ℕ) (q s : Mesh 1) (A₁ : Channel q.sides M)
    (A₂ : Channel s.sides M) (J I : Laws M) (ε : ℝ) (P : Fin n → Label)
    (x : Fin n → Site q.sides) (y : Fin n → Site s.sides) (u : Fin n → Axis → ℤ) :=
  let z := localRead k P ⟨q,x,u⟩
  residual p j q s A₁ A₂ J I ε (fun U => productMark k q P x U - z)
    (fun U => productMark k s P y U - z)

def ProductsBound (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (j n : ℕ) (q s : Mesh 1) :=
  ∀ {M : Shape} {A₁ : Channel q.sides M} {A₂ : Channel s.sides M} {J I : Laws M}
    {F ε : ℝ} {b m : ℕ}, Chosen p m₀ ρ b m F q s A₁ A₂ J I ε → 0 ≤ ε →
    ∀ (P : Fin n → Label) (x : Fin n → Site q.sides) (y : Fin n → Site s.sides)
      (u v : Fin n → Axis → ℤ),
    ‖localRead k P ⟨s,y,v⟩ - localRead k P ⟨q,x,u⟩‖ ≤ frontBill j (17^n+1) q s +
      productResidual p j q s A₁ A₂ J I ε P x y u

theorem Regime.products (r : Regime p m₀ ρ) (w : L ∈ sizes)
    (x : Tendsto Q G (approach thermalNode L)) (y : Tendsto R₂ G (approach thermalNode L))
    (e : ∀ᶠ i in G, (R₂ i).a ≤ (Q i).a) (g : Inside p ρ j L) (hn : 0 < n) :
    ∀ᶠ i in G, ProductsBound p m₀ ρ j n (Q i) (R₂ i) := by
  filter_upwards [r.marks w x x (Eventually.of_forall fun _ => le_rfl) g hn,
    r.marks w x y e g hn] with i a b M A₁ A₂ J I F ε d m c h P u v t t₁
  let o : Observation 1 n := ⟨Q i,u,t⟩
  exact c.payment h (product_cont k _ P u) (product_cont k _ P v) (product_read k P o)
    (a.2 P o rfl u) (b.2 P o rfl v)

end MarkFlow

end YMCS.Marked.Shell
end
