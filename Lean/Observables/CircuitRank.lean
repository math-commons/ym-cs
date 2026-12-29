import CircuitNull

/-!
# A common recurrence for the correlations with arbitrary opposite translates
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

structure Tail (V : Ultrafilter ι) (l d : ℕ) (β₀ : ι → ℝ) (a b s : ι → ℕ) : Prop where
  legal : ∀ᶠ i in (V:Filter ι), 0 ≤ β₀ i
  dies : Tendsto (fun i => rates l β₀ a b i d ^ s i) (↑V) (𝓝 0)

lemma Rank.conjugate (a : Rank m (fun n => conj (f n))) : Rank m f := by
  obtain ⟨c,w,e⟩ := a
  refine ⟨star c,by rw [norm_star,w],?_⟩
  intro n
  have v := congrArg conj (e n)
  simpa only [map_sum,map_mul,starRingEnd_self_apply,map_zero,Pi.star_apply,
    Complex.star_def] using v

theorem Tail.rows (a : Tail V l d β₀ a₀ b₀ s₀) (e : d^2 < m)
    (h : Limited (↑V) l β₀ a₀ b₀ r₀ n₀ L₀)
    (p : ∀ n, ∃ M, Allowed (↑V) l β₀ a₀ b₀ r₀ n₀ M ∧
      ∀ j : Fin m, Tendsto (fun i =>
        pairing (β₀ i) l (a₀ i) (b₀ i) (r₀ i) (n₀ i) (s₀ i) (M i) (L₀ i j))
        (↑V) (𝓝 (f (n+j.val)))) : Rank m f := by
  obtain ⟨Z,c,w,v,z⟩ := h.dies a.legal e a.dies
  refine ⟨c,w,?_⟩
  intro n
  obtain ⟨_,u,y⟩ := p n
  exact z.row a.legal h u v y

theorem Tail.columns (a : Tail V l d β₀ a₀ b₀ s₀) (e : d^2 < m)
    (h : Limited (↑V) l β₀ a₀ b₀ r₀ n₀ L₀)
    (p : ∀ n, ∃ M, Allowed (↑V) l β₀ a₀ b₀ r₀ n₀ M ∧
      ∀ j : Fin m, Tendsto (fun i =>
        pairing (β₀ i) l (a₀ i) (b₀ i) (r₀ i) (n₀ i) (s₀ i) (L₀ i j) (M i))
        (↑V) (𝓝 (f (n+j.val)))) : Rank m f := by
  refine Rank.conjugate (a.rows e h ?_)
  intro n
  obtain ⟨M,u,y⟩ := p n
  refine ⟨M,u,fun j => ?_⟩
  refine (Complex.continuous_conj.continuousAt.tendsto.comp (y j)).congr' ?_
  filter_upwards [a.legal,u.legal,(h j).legal] with i b t x
  have z := two x t
  exact pair_symm b l (a₀ i) (b₀ i) (n₀ i) (s₀ i) z.2 z.cont 0 1

#print axioms Rank.conjugate
#print axioms Tail.rows
#print axioms Tail.columns

end YMCS.Marked.Corner.Circuit
