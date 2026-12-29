import CloverShellAcceptedPower
/-! For every ordered pair within the growth range the same two estimates hold on every eligible channel. -/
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

def AllLow (p : Setup l τ k) (m₀ : ℕ+) (ρ : ℝ) (n : ℕ) (o : Mesh 1) :=
  ∀ b m : ℕ, b ≤ m → RoomFor l ρ o m (4*n) →
    ∀ q s, Refines l b o q → Refines l m o s →
    ∀ {J : Laws o.sides} {A : Channel s.sides o.sides},
      Eligible p m₀ ρ m (beta 1 o.a) s J A → Low p n o q s A

theorem Regime.all_low (r : Regime p m₀ ρ) (w : L ∈ sizes) (h : 0 < n) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, AllLow p m₀ ρ n o := by
  filter_upwards [physical_sizes l k w h,r.funded w,room_pay l r.saving 4 L,
    room_pay l r.saving (4*n) L] with o x y u v b m i g q s Q S J A a
  have f := y.eligible r a
  obtain ⟨d,t⟩ := x b m i q s Q S
  constructor
  · have e := f.power (by norm_num : (0:ℝ) < 18)
      ((diagonal_cont k s).sub continuous_const) d (u _ _ S (g.mono le_rfl (by omega)))
    norm_num at e
    exact e
  intro P b m j
  exact f.power (by positivity) ((product_cont k s P m).sub continuous_const)
    (t P b m j) (v _ _ S g)

lemma RoomFor.grows (l : ℕ+) (r : 0 < ρ) (j : ℕ) (L : Period) (n : ℕ) :
    ∀ᶠ o : Mesh 1 in approach thermalNode L, RoomFor l ρ o n j := by
  have v : 0 < Forest.rejectionRate l ρ := by unfold Forest.rejectionRate; positivity
  have y := ((large_beta (spacing L)).const_mul_atTop v).atTop_div_const
    (by norm_num : (0:ℝ) < 2)
  exact y.eventually (eventually_ge_atTop _)

end MarkFlow

end YMCS.Marked.Shell
end
