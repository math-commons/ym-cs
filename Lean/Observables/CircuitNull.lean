import CircuitSuppress

/-!
# Passing a missing Gram direction to correlations with an additional probe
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

def pairing (β : ℝ) (l a b r n s : ℕ) (f g : Input → ℂ) :=
  atBox β l (face 2 r s f g) a b (ticks r n s)

lemma price_ge (p : 0 ≤ β) (l a b r n s : ℕ) :
    1 ≤ Real.exp (Lattice.error β l (ticks r n s) a b) :=
  Real.one_le_exp_iff.mpr (Lattice.error_nn p (by unfold Freeze.ticks;omega) _ _ _)

lemma uncharge (p : 0 ≤ β) (l a b n s : ℕ) (h : Charted 2 r L)
    (u : With 2 r f₀) (c : Fin m → ℂ) (e : (charge β l a b r n 0 f₀ f₀).re ≤ B) :
    ‖∑ i, c i * pairing β l a b r n s f₀ (L i)‖^2 ≤
      Freeze.scaled β l a b r n L s c * B := by
  obtain ⟨_,_,g⟩ := represent p l a b h.2 h.cont
  have y := charge_combination p l a b n s h u c
  refine le_trans ?_ (y.trans (mul_le_mul_of_nonneg_left
    ((charge_self p l a b n s u).2.trans e) (g.nn ..)))
  unfold charge
  simp only [mul_left_comm (c _) (↑(Real.exp _):ℂ),← mul_sum]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (le_mul_of_one_le_left (norm_nonneg _) (price_ge p ..)) _

lemma Dies.row (z : Dies V l β₀ a₀ b₀ r₀ n₀ s₀ L₀ Z)
    (p : ∀ᶠ i in (V:Filter ι), 0 ≤ β₀ i) (h : Limited (↑V) l β₀ a₀ b₀ r₀ n₀ L₀)
    (u : Allowed (↑V) l β₀ a₀ b₀ r₀ n₀ F₀) (v : Tendsto Z (↑V) (𝓝 c))
    {w : Fin m → ℂ} (y : ∀ j, Tendsto (fun i =>
      pairing (β₀ i) l (a₀ i) (b₀ i) (r₀ i) (n₀ i) (s₀ i) (F₀ i) (L₀ i j)) (↑V) (𝓝 (w j))) :
    ∑ i, c i * w i = 0 := by
  obtain ⟨B,e⟩ := u.limit
  obtain ⟨_,t⟩ := h.uniform
  have g := tendsto_finsetSum univ fun j _ => (tendsto_pi_nhds.mp v j).mul (y j)
  unfold Dies at z
  have q := z.mul_const B
  rw [zero_mul] at q
  refine norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (le_of_tendsto_of_tendsto (g.norm.pow 2) q ?_) (sq_nonneg _)))
  filter_upwards [p,t,u.legal,e] with i b a x j
  exact uncharge b _ _ _ _ _ a.1 x _ j

#print axioms price_ge
#print axioms uncharge
#print axioms Dies.row

end YMCS.Marked.Corner.Circuit
