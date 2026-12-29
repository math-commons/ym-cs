import CrossoverRoot

/-!
# The short length provides enough exponential range for every fixed dilation
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

variable {H : α → Mesh 1} {j₀ : Axis}

variable {D : α → Mesh 1}


open Dominance (Approximates reads paid sampleSum Squared)
open Torus.Bridge Torus.Rigid
open Stress (unitWeight)
variable {r : α → ℕ} {W : α → Torus.Bridge.Chart.Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

variable {S : Finset ℝ} {c b : ℝ → ℝ}

variable {I J : Type} {P : ℕ → ℝ} {D₀ : ℕ → ℝ → ℝ}
variable {κ : I → ℝ} {τ : J → ℝ} {Λ : I → ℝ → ℝ} {Γ : J → ℝ → ℝ}

variable {K₁ : Type} {υ : K₁ → ℝ}
variable {P₁ : J → K₁ → ℝ → ℝ} {P₂ : K₁ → I → ℝ → ℝ} {P₃ : I → J → ℝ → ℝ}
variable {R : I → J → K₁ → α → ℝ}

lemma Scale.short_bounds (a : Scale φ G T) :
    ∀ᶠ i in φ, (innerLength G T i:ℝ)/T i ≤ 2 / rootLength (G i) (T i) ∧
      (T i:ℝ) / innerLength G T i ≤ rootLength (G i) (T i) := by
  filter_upwards [a.live,a.spacing.eventually_lt_const zero_lt_one,
    a.root.eventually (eventually_ge_atTop 1)] with i p q r
  exact short_ratio (G i) p (q.le.trans r)

lemma Scale.short_zero (a : Scale φ G T) :
    Tendsto (fun i => (innerLength G T i:ℝ)/T i) φ (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (a.root.const_div_atTop 2)
    (.of_forall fun i => by positivity) (a.short_bounds.mono fun _ u => u.1)

lemma Scale.short_below (a : Scale φ G T) : ∀ᶠ i in φ, innerLength G T i ≤ T i := by
  filter_upwards [a.live,a.short_zero.eventually_lt_const zero_lt_one] with i p b
  exact Nat.cast_le.mp ((div_le_one (Nat.cast_pos.mpr p)).mp b.le)

lemma Scale.small_cost (a : Scale φ G T) (p : 0 < ρ) (K : ℕ) :
    Tendsto (fun i => aspect (G i) (innerLength G T i) (K*T i) ρ) φ (𝓝 0) := by
  have u := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ρ p).comp a.root).const_mul
    (K:ℝ)
  rw [mul_zero] at u
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    (.of_forall fun i => by unfold aspect; positivity) ?_
  filter_upwards [a.short_bounds] with i b
  simp only [Function.comp_apply,aspect,Nat.cast_mul,rpow_one,mul_div_assoc,mul_assoc]
  rw [neg_mul]
  refine mul_le_mul_of_nonneg_left (mul_le_mul b.2 (exp_le_exp.mpr ?_)
    (exp_pos _).le (sqrt_nonneg _)) (Nat.cast_nonneg _)
  exact neg_le_neg (mul_le_mul_of_nonneg_left (short_size _ _).1 p.le)

lemma Scale.inside (a : Scale φ G T) (p : Clover.Domain l d σ) :
    ∃ U, Clover.Window φ G (innerLength G T) U (stretch d σ) ∧ ∀ᶠ i in φ, T i ≤ U i := by
  obtain ⟨K,v⟩ := a.comparable
  refine ⟨fun i => K*T i,⟨a.spacing,a.short_top,?_,a.small_cost
    (stretch_pos p.rank p.rate) K⟩,?_⟩
  · filter_upwards [a.short_below,v] with i u e j
    exact ⟨u.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (e j).1),(e j).2⟩
  filter_upwards [v] with i b
  exact (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans ((b 0).1.trans (b 0).2)

#print axioms Scale.short_bounds
#print axioms Scale.short_zero
#print axioms Scale.short_below
#print axioms Scale.small_cost
#print axioms Scale.inside

end YMCS.Five.Exterior.Counts.Crossover
