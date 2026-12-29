import CloverShellStationTarget
/-! The ratio on a grid is the installed channel's own normalized integral with the actual signed density. -/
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

theorem station_values (v : Installed plan₀ ε p m₀ ρ θ q j (chosenRule plan₀ ε p m₀ ρ θ q)) :
    let o := parentAt l θ q
    let F := beta 1 o.a
    Entrance l ((plan₀.book j).q/2) F o.sides ∧
    ∃ A : Channel q.sides o.sides, Joined plan₀ ε j q.sides (gridDepth l.val θ q) o.sides F A ∧
      ∀ T : Field q.sides → ℂ, stationRatio plan₀ ε p m₀ ρ θ q T =
        capture A (radius F) (fun U => density (beta 1 q.a) k U * T U) /
        capture A (radius F) (density (beta 1 q.a) k) := by
  obtain ⟨h,f,w⟩ := v
  exact ⟨f,_,w,fun T => core_value _ h T⟩

theorem chosen_partition (reg : Regime p₀ m₀ ρ) (f : FaceRange p₀ m₀ ρ)
    (tr : Tracing p₀ γ D P₀ H₀) (good : Expands plan₀ ε)
    (a : 0 < θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (j : ℕ) :
    ∀ᶠ i in G, ∃ z : ∃ A, Available p₀ m₀ ρ θ (Q i) A,
      let F := beta 1 (parentAt l θ (Q i)).a
      let A := z.choose.protectedBy (chosenRule plan₀ ε p₀ m₀ ρ θ (Q i)) F
      let D := capture A (radius F) (density (beta 1 (Q i).a) 0)
      Joined plan₀ ε (chosenDepth plan₀ ε p₀ m₀ ρ θ (Q i)) (Q i).sides
          (gridDepth l.val θ (Q i)) (parentAt l θ (Q i)).sides F A ∧
        D ≠ 0 ∧ ‖1 - D / num (Q i) 0‖ ≤ (Q i).a^j := by
  have e := adapt_rapid (chosenRule plan₀ ε p₀ m₀ ρ θ) reg f tr a.le c w x d
    (fun _ _ => 1) (fun _ => continuous_const) zero_lt_one (j:=0)
    (Eventually.of_forall fun _ _ => by simp)
  filter_upwards [chosen_works reg tr good a c w x d,e j,e 1,
    ((spacing L).comp x).eventually (gt_mem_nhds zero_lt_one)] with i m u v g
  obtain ⟨z,_,b⟩ := m
  simp only [expectation_one,coreRead,dif_pos z,mul_one,pow_one] at u v
  refine ⟨z,b,?_,u⟩
  intro l₀
  rw [l₀,zero_div,sub_zero,norm_one] at v
  exact g.not_ge v

end MarkFlow

end YMCS.Marked.Shell
end
