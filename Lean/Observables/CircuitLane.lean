import CircuitRead

/-!
# Equally spaced insertions on an exact periodic orbit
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

def stepAt (J : ι → ℕ) (n : ℕ) (i : ι) := n * J i
def spanSize (d : ℕ) := 2*(d^2+1)

structure Lane (V : Ultrafilter ι) (l d : ℕ) (β₀ : ι → ℝ)
    (a b r T J : ι → ℕ) (f g : ι → Input → ℂ) (p : ℕ) : Prop where
  period : 0 < p
  counts : ∀ᶠ i in (V:Filter ι), T i = p * J i
  heat : ∃ z : ℝ, z ≠ 0 ∧ Tendsto (heatAt l β₀ a b T) (↑V) (𝓝 z)
  first : Separated V l d β₀ a b r T J f g
  last : Separated V l d β₀ a b r T (stepAt J (spanSize d+1)) f g

lemma Lane.slide (a : Lane V l d β₀ a₀ b₀ r₀ T J F₀ G₀ p)
    (e : o ≠ 2) (M K : ι → ℕ) :
    Lane V l d β₀ a₀ b₀ r₀ T J (placed o M F₀) (placed o K G₀) p :=
  ⟨a.period,a.counts,a.heat,a.first.slide e M K,a.last.slide e M K⟩

lemma Lane.periodic (a : Lane V l d β₀ a₀ b₀ r₀ T J F₀ G₀ p)
    (w : ∀ n, Tendsto (readPair l β₀ a₀ b₀ T (stepAt J n) F₀ G₀) (↑V) (𝓝 (f n))) :
    Function.Periodic f p := by
  intro n
  apply tendsto_nhds_unique_of_eventuallyEq (w (n+p)) (w n)
  filter_upwards [a.counts,a.first.space] with i e u
  have v : (dim (T i) (a₀ i) (b₀ i) 2).val = T i := height _ _ (by omega)
  rw [readPair,readPair,stepAt,stepAt,add_mul,← e]
  simpa only [one_mul,v] using
    box_wrap (β₀ i) l (a₀ i) (b₀ i) (T i) (n*J i) 1 2 (F₀ i) (G₀ i)

lemma window_ticks {i : ι} (e : r₀ i < J i) (u : 2*stepAt J (N+1) i < T i) (b : j ≤ N) :
    Freeze.ticks (r₀ i) (room T (stepAt J (N+1)) i + extra N (J i) j)
      (offset (gap r₀ J i) (J i) j) = T i := by
  have y : (N-j)*J i + j*J i = N*J i := by rw [← add_mul,Nat.sub_add_cancel b]
  simp only [room,stepAt,add_mul,one_mul,extra,offset,gap,Freeze.ticks,mul_assoc] at u ⊢
  omega

lemma window_distance {i : ι} (e : r₀ i < J i) (j : ℕ) :
    r₀ i + offset (gap r₀ J i) (J i) j + 1 = stepAt J (j+1) i := by
  rw [stepAt,add_mul,one_mul,offset,gap]
  omega

#print axioms Lane.slide
#print axioms Lane.periodic
#print axioms window_ticks
#print axioms window_distance

end YMCS.Marked.Corner.Circuit
