import CircuitLane

/-!
# Constancy along the time circle from one transverse translation relation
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

lemma Tail.track (a : Tail V l d β₀ a₀ b₀ s₀) (J : ι → ℕ) :
    ∃ A : Fin d → ℝ, Track V (rates l β₀ a₀ b₀) s₀ J A := by
  apply track_exists _ _ _ a.dies
  filter_upwards [a.legal] with i b
  intro j
  have u := bare_valid (l:ℤ) (a₀ i) (b₀ i) b
  exact ⟨div_nonneg (u.1 _) u.top.le,(div_le_one u.top).mpr (u.2.1 (Nat.zero_le j))⟩

theorem Lane.steady (a : Lane V l d β₀ a₀ b₀ r₀ T J F₀ G₀ p)
    (w : ∀ n, Tendsto (readPair l β₀ a₀ b₀ T (stepAt J n) F₀ G₀) (↑V) (𝓝 (f n)))
    (q : Rank (d^2+1) f) : Steady d p f := by
  obtain ⟨A,t⟩ := a.first.tail.track J
  obtain ⟨B,b,h⟩ := a.heat
  have v := a.last.x.cross a.last.y
  refine ⟨q,a.periodic w,quotient A,t.nn,?_⟩
  apply t.expand (N:=spanSize d) _ (v.bounded a.first.tail.legal) _ h b
  · intro j y
    refine (w (j+1)).congr' ?_
    filter_upwards [a.first.space,a.first.right] with i e r
    change readPair l β₀ a₀ b₀ T (stepAt J (j+1)) F₀ G₀ i =
      atBox (β₀ i) l (face 2 (r₀ i) (offset (gap r₀ J i) (J i) j)
        (F₀ i) (turned r₀ G₀ i)) (a₀ i) (b₀ i) (T i)
    rw [turned,Freeze.face,back_twice r.2,window_distance e.1]
    rfl
  · filter_upwards [a.first.tail.legal,a.last.x.legal,a.last.y.legal] with _ x y z
    exact ⟨x,two y z⟩
  intro j y
  filter_upwards [a.first.space,a.last.space] with _ e r
  exact window_ticks e.1 r.2 y.le

#print axioms Tail.track
#print axioms Lane.steady

end YMCS.Marked.Corner.Circuit
