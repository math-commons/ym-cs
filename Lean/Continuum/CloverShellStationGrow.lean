import CloverShellStationChoose
/-! Along moving rectangular tori, every fixed number of initial integrations eventually admits unmasked stationary windows. -/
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

open Forest (Tall)
variable {r b : ℝ} {hr : 0 ≤ r} {plan₀ : Sequence l τ hr b t}
variable {win : Window l M} {δ : ℝ}

def Expands (plan₀ : Sequence l τ hr b t) (ε : ℝ) :=
  ∀ δ : ℝ, 0 < δ → ∀ j : ℕ, ∀ᶠ F : ℝ in atTop, PrefixAt plan₀ ε δ j F

theorem expanding_sequence (hl : 2 ≤ l.val) (ht : 0 < τ) :
    ∃ (r m t : ℝ) (g : 0 < r) (u : Sequence l τ g.le m t),
      ∀ ε : ℝ, 0 < ε → ε < 1/2 → Expands u ε := by
  obtain ⟨r,m,H,t,g,hm,hH,h,a,co,⟨u⟩⟩ := sequence_exists l hl ht
  exact ⟨r,m,t,g,u,fun _ ep es _ d₀ => prefix_control g h a ht hm hH co u d₀ ep es⟩

theorem eventually_feasible (reg : Regime p m₀ ρ) (tr : Tracing p γ D P₀ H₀) (good : Expands plan₀ ε)
    (a : 0 < θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (j : ℕ) :
    ∀ᶠ i in G, j ∈ feasible plan₀ ε p m₀ ρ θ (Q i) := by
  have z := parent_limit reg.two a.le c w x d
  obtain ⟨δ,h,b₀⟩ := floor_limit w z
  have k := (depth_grows reg.two a L).comp x
  filter_upwards [available reg tr a.le c w x d,b₀,k.eventually (eventually_ge_atTop j),
    z.eventually (entrance_approach l (half_pos (plan₀.book j).real) w),
    z.eventually ((large_beta (spacing L)).eventually (good δ h j))] with i u f e z₀ y
  obtain ⟨J,o⟩ := u.choose_spec.2
  obtain ⟨I,v⟩ := o.linked
  obtain ⟨n,b₁,m⟩ := smallest f
  have n₀ : 0 < n := by exact_mod_cast (mul_pos h y.1).trans_le m
  obtain ⟨rule,s⟩ := v.join reg.two reg.heat y n₀ b₁ m e
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le e),rule,u,z₀,s⟩

end MarkFlow

end YMCS.Marked.Shell
end
