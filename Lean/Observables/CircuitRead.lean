import CircuitSpace

/-!
# Compactness and finite translation rank of signed separated correlations
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.Corner.Circuit
variable {m n p j N : ℕ} {x : ℝ} {f g : ℕ → ℂ}
variable {I : Type} {S : Finset I} {c : Fin m → ℂ}

variable {d k r t s a b : ℕ} {u : ℕ → ℝ} {β : ℝ}

open Torus Torus.Rigid Torus.Bridge Chart
open WilsonSlice TimeCycle Plane Strip
open Five.Exterior.Strip.Cutoff
open Five.Exterior.Strip Torus.ShortTrace
open Stress (bareList leafLog bare_valid TwoStep unitWeight)
open Freeze
open Dominance (markMass markMass_nn)
variable {l : ℕ} {Y : ℕ → Cutoff.Panel}
variable {W : ∀ j, Fin m → WilsonSlice.Mat (Y j).J}
variable {L : Fin m → Input → ℂ}
variable {ι : Type} {φ : Filter ι} {V : Ultrafilter ι}

variable {X : ι → ℕ → ℝ} {A : Fin d → ℝ} {J R : ι → ℕ}
variable {F : ι → ℕ → ℕ → ℝ} {B : ℝ}

open InfiniteBox (quad quad_limit)
variable {U : ι → ℕ → (Fin 2 → ℂ) → ℝ} {P : ι → ℝ}
variable {z : PairIndex d → ℝ}

open Five.Exterior.Slab.AlongTime
variable {a₀ b₀ r₀ n₀ s₀ t₀ : ι → ℕ} {β₀ : ι → ℝ} {L₀ : ι → Fin m → Input → ℂ}

open InfiniteBox.Crossing (realize self_real)
open scoped InnerProductSpace ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {f₀ g₀ : Input → ℂ} {F₀ G₀ : ι → Input → ℂ}

variable {Z : ι → Fin m → ℂ}

open Cyclic
variable {o : Axis} {i₀ j₀ : ℕ}

variable {D T M K : ι → ℕ}

lemma pairing_le (p : 0 ≤ β) (l a b r n s : ℕ) (f g : Input → ℂ) :
    ‖pairing β l a b r n s f g‖ ≤ ‖charge β l a b r n s f g‖ := by
  rw [charge,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact le_mul_of_one_le_left (norm_nonneg _) (price_ge p ..)

theorem Separated.limit (a : Separated V l d β₀ a₀ b₀ r₀ T D F₀ G₀) :
    ∃ z : ℂ, Tendsto (readPair l β₀ a₀ b₀ T D F₀ G₀) (↑V) (𝓝 z) := by
  obtain ⟨b,w⟩ := a.x.limit
  obtain ⟨c,y⟩ := a.y.limit
  have t : ∀ᶠ i in (V:Filter ι), readPair l β₀ a₀ b₀ T D F₀ G₀ i ∈
      Metric.closedBall (0:ℂ) (max b c) := by
    filter_upwards [w,y,a.x.legal,a.y.legal,a.tail.legal,a.pair] with i u v e f p g
    rw [Metric.mem_closedBall,dist_zero_right,← g]
    exact (pairing_le p ..).trans (charge_limit p _ _ _ _ _ e f (u.trans (le_max_left _ _))
      (v.trans (le_max_right _ _)))
  obtain ⟨z,_,v⟩ := (isCompact_closedBall (0:ℂ) (max b c)).ultrafilter_le_nhds
    (V.map (readPair l β₀ a₀ b₀ T D F₀ G₀)) (le_principal_iff.mpr t)
  exact ⟨z,v⟩

lemma placed_zero (o : Axis) (F : ι → Input → ℂ) : placed o 0 F = F :=
  funext fun _ => push_zero _ _

theorem Separated.rank_left (a : Separated V l d β₀ a₀ b₀ r₀ T D F₀ G₀)
    (e : o ≠ 2) (J : ι → ℕ) (w : ∀ n, Tendsto (readPair l β₀ a₀ b₀ T D
      (placed o (fun i => n*J i) F₀) G₀) (↑V) (𝓝 (f n))) : Rank (d^2+1) f := by
  refine a.tail.left a.x a.y e J fun n => (w n).congr' ?_
  have u := a.slide e (fun i => n*J i) 0
  rw [placed_zero] at u
  exact u.pair.symm

theorem Separated.rank_right (a : Separated V l d β₀ a₀ b₀ r₀ T D F₀ G₀)
    (e : o ≠ 2) (J : ι → ℕ) (w : ∀ n, Tendsto (readPair l β₀ a₀ b₀ T D
      F₀ (placed o (fun i => n*J i) G₀)) (↑V) (𝓝 (f n))) : Rank (d^2+1) f := by
  refine a.tail.right a.x a.y e J fun n => (w n).congr' ?_
  have u := a.slide e 0 (fun i => n*J i)
  rw [placed_zero] at u
  have v := u.pair.symm
  filter_upwards [v] with i r
  rw [r,turned,placed,push_back e]
  rfl

#print axioms pairing_le
#print axioms Separated.limit
#print axioms placed_zero
#print axioms Separated.rank_left
#print axioms Separated.rank_right

end YMCS.Marked.Corner.Circuit
