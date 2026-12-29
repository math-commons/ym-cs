import CellTargets
/-!
# Midpoint interpolation without off-lattice continuity
The gap at the middle point controls every intermediate site in the first half.
There is no loss depending on the number of sites.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace ConvexMesh
variable {f : ℕ → ℝ} {L i a b : ℕ} {E : ℝ}

def Mid (f : ℕ → ℝ) := ∀ i j k : ℕ, j+j=i+k → 2*f j ≤ f i + f k

lemma Mid.rising (h : Mid f) (x : f a < f (a+1)) (y : a ≤ b) :
    f b < f (b+1) := by
  induction b, y using Nat.le_induction with
  | base => exact x
  | succ n _ ih => linarith only [ih,h n (n+1) (n+1+1) (by omega)]

lemma Mid.ceiling (h : Mid f) (x : f 0 ≤ E) (y : f b ≤ E) (e : i ≤ b) :
    f i ≤ E := by
  induction i with
  | zero => exact x
  | succ n ih =>
    by_contra! u
    have d := lt_of_le_of_lt (ih (by omega)) u
    have s : StrictMonoOn f (Set.Ici n) := by
      intro j hj k _ jk
      have l : n ≤ j := hj
      induction k, jk using Nat.le_induction with
      | base => exact h.rising d l
      | succ k le ih => exact (ih (show n ≤ k by omega)).trans (h.rising d (by omega))
    have z : f (n+1) ≤ f b := s.monotoneOn (by simp) (show n ≤ b by omega) e
    exact u.not_ge (z.trans y)

def ray (p q : ℝ) (L i : ℕ) := p + (i:ℝ) * ((q-p)/L)

lemma ray_left (p q : ℝ) (L : ℕ) : ray p q L 0 = p := by simp [ray]
lemma ray_right (p q : ℝ) (u : 0 < L) : ray p q L L = q := by
  rw [ray,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr u.ne')]
  ring

lemma ray_twice (p q : ℝ) (u : 0 < L) : ray p q L (L+L) = 2*q-p := by
  rw [ray,Nat.cast_add,add_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr u.ne')]
  ring

lemma Mid.residual (h : Mid f) (p q : ℝ) (L : ℕ) :
    Mid (fun i => f i - ray p q L i) := by
  intro i j k e
  have g : (j:ℝ)+j = i+k := by exact_mod_cast e
  simp only [ray]
  linarith only [h _ _ _ e,congrArg (fun x => x*((q-p)/L)) g]

theorem Mid.chord (h : Mid f) (u : 0 < L)
    (y : f 0 + f (L+L) - 2*f L ≤ E) (e : i ≤ L) :
    -E ≤ f i - ray (f 0) (f L) L i ∧ f i - ray (f 0) (f L) L i ≤ 0 := by
  let g i := f i - ray (f 0) (f L) L i
  have z : Mid g := h.residual _ _ _
  have a : g 0 = 0 := by simp [g,ray_left]
  have b : g L = 0 := by simp [g,ray_right _ _ u]
  have c : g (L+L) ≤ E := by
    unfold g
    rw [ray_twice _ _ u]
    linarith only [y]
  have d : 0 ≤ E := by linarith only [a,b,c,z 0 L (L+L) (by omega)]
  have v : g (L+L-i) ≤ E := z.ceiling (a.le.trans d) c (by omega)
  exact ⟨show -E ≤ g i by linarith only [z i L (L+L-i) (by omega),v,b],
    z.ceiling a.le b.le e⟩
end ConvexMesh

#print axioms ConvexMesh.Mid.ceiling
#print axioms ConvexMesh.Mid.residual
#print axioms ConvexMesh.Mid.chord

end FiveBox
end YMCS.Marked.FiniteLevel
