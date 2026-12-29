import CircuitGramForm

/-!
# Controlling every transverse translate by a diagonal reading at zero gap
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

lemma charge_gram (p : 0 ≤ β) (l a b n s : ℕ) (v : With 2 r f₀) (w : With 2 r g₀) :
    ‖charge β l a b r n s f₀ g₀‖^2 ≤ (charge β l a b r n s f₀ f₀).re *
      (charge β l a b r n s g₀ g₀).re := by
  obtain ⟨u,e⟩ := block_vectors p l a b n s (two v w)
  change ‖charge β l a b r n s (![g₀,f₀] 1) (![g₀,f₀] 0)‖^2 ≤
    (charge β l a b r n s (![g₀,f₀] 1) (![g₀,f₀] 1)).re *
    (charge β l a b r n s (![g₀,f₀] 0) (![g₀,f₀] 0)).re
  rw [← e,← e,← e,self_real,self_real,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

lemma charge_self (p : 0 ≤ β) (l a b n s : ℕ) (v : With 2 r f₀) :
    (charge β l a b r n s f₀ f₀).re ∈ Set.Icc 0 (charge β l a b r n 0 f₀ f₀).re := by
  have h := two v v
  obtain ⟨_,_,u⟩ := represent p l a b h.2 h.cont
  have z (k) : Freeze.scaled β l a b r n ![f₀,f₀] k ![1,0] =
      (charge β l a b r n k f₀ f₀).re := by
    rw [← block_scaled,first_entry]
    rfl
  rw [← z s,← z 0]
  exact ⟨u.nn _ _ _,u.anti _ _ (Nat.zero_le _)⟩

lemma charge_adjoint (p : 0 ≤ β) (l a b n s : ℕ) (v : With 2 r f₀) (w : With 2 r g₀) :
    conj (charge β l a b r n s f₀ g₀) = charge β l a b r n s g₀ f₀ := by
  have t := two v w
  unfold charge
  rw [map_mul,Complex.conj_ofReal]
  exact congrArg (_ * ·) (pair_symm p l a b n s t.2 t.cont 0 1)

lemma charge_limit (p : 0 ≤ β) (l a b n s : ℕ) (v : With 2 r f₀) (w : With 2 r g₀)
    (c : (charge β l a b r n 0 f₀ f₀).re ≤ B)
    (e : (charge β l a b r n 0 g₀ g₀).re ≤ B) : ‖charge β l a b r n s f₀ g₀‖ ≤ B := by
  have u := charge_self p l a b n s v
  have t := charge_self p l a b n s w
  have y := u.2.trans c
  refine le_of_sq_le_sq ?_ (u.1.trans y)
  rw [sq B]
  exact (charge_gram p l a b n s v w).trans (mul_le_mul y (t.2.trans e) t.1 (u.1.trans y))

#print axioms charge_gram
#print axioms charge_self
#print axioms charge_adjoint
#print axioms charge_limit

end YMCS.Marked.Corner.Circuit
