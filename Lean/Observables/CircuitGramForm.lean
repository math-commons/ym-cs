import CircuitGram

/-!
# A common Hilbert space for ground-normalized signed pairings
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

def charge (β : ℝ) (l a b r n s : ℕ) (f g : Input → ℂ) :=
  (Real.exp (Lattice.error β l (ticks r n s) a b):ℂ) *
    atBox β l (face 2 r s f g) a b (ticks r n s)

def blockGram (β : ℝ) (l a b r n : ℕ) (L : Fin m → Input → ℂ) (s : ℕ) (i j : Fin m) :=
  charge β l a b r n s (L j) (L i)

lemma block_scaled (β : ℝ) (l a b r n : ℕ) (L : Fin m → Input → ℂ) (s : ℕ)
    (c : Fin m → ℂ) :
    quad (blockGram β l a b r n L s) c = Freeze.scaled β l a b r n L s c :=
  quad_scale (pairAt β l a b r n L s) c _

theorem block_vectors (p : 0 ≤ β) (l a b n s : ℕ) (h : Charted 2 r L) :
    ∃ v : Fin m → EuclideanSpace ℂ (Fin m), ∀ i j,
      ⟪v j,v i⟫_ℂ = charge β l a b r n s (L j) (L i) := by
  obtain ⟨_,_,t⟩ := represent p l a b h.2 h.cont
  refine realize (positive_of (blockGram β l a b r n L s) (fun i j => ?_) (fun c => ?_))
  · unfold blockGram charge
    rw [map_mul,Complex.conj_ofReal]
    exact congrArg (_ * ·) (pair_symm p l a b n s h.2 h.cont i j)
  rw [block_scaled]
  exact t.nn n s c

lemma extended_list (h : Charted 2 r L) (a : With 2 r f₀) :
    Charted 2 r (Fin.cons f₀ L) := by
  constructor
  · exact Fin.cases (by simpa using a.1) (fun i => by simpa using h.1 i)
  exact Fin.cases (by simpa using a.2) (fun i => by simpa using h.2 i)

theorem charge_combination (p : 0 ≤ β) (l a b n s : ℕ) (h : Charted 2 r L)
    (u : With 2 r f₀) (c : Fin m → ℂ) :
    ‖∑ i, c i * charge β l a b r n s f₀ (L i)‖^2 ≤
      Freeze.scaled β l a b r n L s c * (charge β l a b r n s f₀ f₀).re := by
  obtain ⟨v,w⟩ := block_vectors p l a b n s (extended_list h u)
  have y := combination (fun i : Fin m => v i.succ) (v 0) c
  rw [← block_scaled]
  simp only [w,Fin.cons_zero,Fin.cons_succ] at y
  exact y

#print axioms block_scaled
#print axioms block_vectors
#print axioms extended_list
#print axioms charge_combination

end YMCS.Marked.Corner.Circuit
