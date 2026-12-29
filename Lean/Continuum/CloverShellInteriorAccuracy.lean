import CloverShellInteriorRead
/-! Arbitrarily small algebraic errors on the signed numerator divided by the positive reference, uniform for polynomially growing insertions. -/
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

theorem weighted_rapid (r : Regime p m₀ ρ) (y : FaceRange p m₀ ρ) (tr : Tracing p γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) (u : 0 < K)
    (b : ∀ᶠ i in G, ∀ U, (Q i).a^j * ‖T i U‖ ≤ K) :
    Rapid Q G (fun i => weightedErr k (Q i) (thinRead p m₀ ρ θ) (T i)) := by
  intro n
  obtain ⟨P,g,z⟩ := power_sparse r.two a c w x d (5*K) j n
  have m := parent_limit r.two a c w x d
  filter_upwards [available r tr a c w x d,m.eventually (y.light r (zero_lt_one.trans_le g) w),b,z]
    with i t l₁ v q
  have e := pow_pos (Q i).pos j
  have k := thin_bound t r.two g l₁ (div_pos u e) (h i)
    (fun U => (le_div_iff₀ e).mpr (by rw [mul_comm]; exact v U))
  refine k.trans (le_trans (le_of_eq ?_) q)
  ring

lemma weight_zero (q : Mesh 1) (H : Reading) (T : Field q.sides → ℂ) :
    ‖weightedErr 0 q H T‖ = ‖expectation (beta 1 q.a) 0 T - H q T‖ := by
  rw [weightedErr,norm_div,norm_mul,Complex.norm_real,zero_reference,Real.norm_of_nonneg (norm_nonneg _),
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (grid_nz 0 q))]

theorem thin_rapid (r : Regime p₀ m₀ ρ) (y : FaceRange p₀ m₀ ρ) (tr : Tracing p₀ γ D P₀ H₀)
    (a : 0 ≤ θ) (c : θ < 1) (w : L ∈ sizes) (x : Tendsto Q G (approach thermalNode L))
    (d : ∀ᶠ i in G, Divisible l θ (Q i)) (T : ∀ i, Field (Q i).sides → ℂ)
    (h : ∀ i, Continuous (T i)) (u : 0 < K)
    (b : ∀ᶠ i in G, ∀ U, (Q i).a^j * ‖T i U‖ ≤ K) :
    Rapid Q G (fun i => expectation (beta 1 (Q i).a) 0 (T i) -
      thinRead p₀ m₀ ρ θ (Q i) (T i)) := by
  simpa only [Rapid,weight_zero] using weighted_rapid r y tr a c w x d T h u b

end MarkFlow

end YMCS.Marked.Shell
end
