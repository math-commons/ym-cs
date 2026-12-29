import CircuitPolar

/-!
# The limiting time samples of signed pairs have a common exponential expansion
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

def rates (l : ℕ) (β₀ : ι → ℝ) (a₀ b₀ : ι → ℕ) (i : ι) :=
  unitWeight (bareList l (β₀ i) (a₀ i) (b₀ i))

def heatAt (l : ℕ) (β₀ : ι → ℝ) (a₀ b₀ t₀ : ι → ℕ) (i : ι) :=
  Real.exp (Lattice.error (β₀ i) l (t₀ i) (a₀ i) (b₀ i))

def LocalBound (φ : Filter ι) (l : ℕ) (β₀ : ι → ℝ) (a₀ b₀ r₀ n₀ : ι → ℕ)
    (L₀ : ι → Fin m → Input → ℂ) :=
  ∀ c, ∃ B : ℝ, ∀ᶠ i in φ, scaled (β₀ i) l (a₀ i) (b₀ i) (r₀ i) (n₀ i) (L₀ i) 0 c ≤ B

def traceForm (l : ℕ) (β₀ : ι → ℝ) (N : ℕ) (a₀ b₀ r₀ n₀ R J : ι → ℕ)
    (L₀ : ι → Fin m → Input → ℂ) (i : ι) (j : ℕ) :=
  scaled (β₀ i) l (a₀ i) (b₀ i) (r₀ i) (n₀ i + extra N (J i) j) (L₀ i)
    (offset (R i) (J i) j)

variable {K : ι → Fin 2 → Input → ℂ}

theorem Track.cover (a : Track V (rates l β₀ a₀ b₀) R J A)
    (p : ∀ᶠ i in (V:Filter ι), 0 ≤ β₀ i ∧ Charted 2 (r₀ i) (K i))
    (y : LocalBound (↑V) l β₀ a₀ b₀ r₀ n₀ K) (N : ℕ) :
    Covered V (quotient A) N (traceForm l β₀ N a₀ b₀ r₀ n₀ R J K) := by
  intro c
  obtain ⟨_,b⟩ := y c
  refine a.sample (F:=fun i t s => scaled (β₀ i) l (a₀ i) (b₀ i) (r₀ i)
      (n₀ i + t) (K i) s c) ?_ b N
  filter_upwards [p] with i g
  exact signed_controls g.1 _ _ _ g.2.2 g.2.cont _ _ _

theorem Track.expand (a : Track V (rates l β₀ a₀ b₀) R J A)
    (p : ∀ᶠ i in (V:Filter ι), 0 ≤ β₀ i ∧ Charted 2 (r₀ i) (K i))
    (y : LocalBound (↑V) l β₀ a₀ b₀ r₀ n₀ K)
    (e : ∀ j, j < N → ∀ᶠ i in (V:Filter ι),
      ticks (r₀ i) (n₀ i + extra N (J i) j) (offset (R i) (J i) j) = t₀ i)
    (h : Tendsto (heatAt l β₀ a₀ b₀ t₀) (↑V) (𝓝 B)) (b : B ≠ 0)
    (v : ∀ j, j < N → Tendsto (fun i => atBox (β₀ i) l
      (face 2 (r₀ i) (offset (R i) (J i) j) (K i 1) (K i 0)) (a₀ i) (b₀ i) (t₀ i))
      (↑V) (𝓝 (f (j+1)))) : Expansion univ (quotient A) N f := by
  apply (a.cover p y N).expand b
  intro j w
  refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp h).mul (v j w)).congr' ?_
  filter_upwards [p,e j w] with i x g
  unfold traceForm Freeze.scaled
  rw [offdiag_eq _ _ (pair_symm x.1 l _ _ _ _ x.2.2 x.2.cont _ _),pairAt,g]
  rfl

#print axioms Track.cover
#print axioms Track.expand

end YMCS.Marked.Corner.Circuit
