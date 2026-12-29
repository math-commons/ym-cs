import StairDistance

/-!
# Geometric movement in each half of a unit interval
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime.Window
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}
variable {Q : Period → ℝ} {r m j N : ℕ} {τ : ℝ}
variable {H : ℝ} {W : Spectrum (Stress.rect Q)} {o : Mesh S}

variable {M i j₀ : ℕ} {e h D α₀ β ρ : ℝ}

def Chain (τ : ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, Drop τ x z ∧ Chain τ n z y

lemma Chain.le (h : Chain τ n x y) (p : 0 < τ) : y ≤ x := by
  induction n generalizing x with
  | zero => rw [Chain] at h;exact h.ge
  | succ n ih =>
    obtain ⟨z,d,t⟩ := h
    exact (ih t).trans (by linarith only [d.1,p])

lemma Chain.split (h : Chain τ (m+n) x y) :
    ∃ z, Chain τ m x z ∧ Chain τ n z y := by
  induction m generalizing x with
  | zero => rw [zero_add] at h;exact ⟨x,rfl,h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    obtain ⟨a,d,t⟩ := h
    obtain ⟨z,b,c⟩ := ih t
    exact ⟨z,⟨a,d,b⟩,c⟩

lemma Drop.left (h : Drop τ x y) (u : d ≤ x) (v : x ≤ d+1/2) :
    5/3*(y-d) ≤ x-d := by
  obtain ⟨_,i,e⟩ := h
  rcases le_or_gt i d with t|t
  · linarith only [(abs_le.mp e).1,u,show (i:ℝ) ≤ d by exact_mod_cast t]
  have j : (d:ℝ)+1 ≤ i := by exact_mod_cast t
  linarith only [(abs_le.mp e).2,j,v,u]

lemma Drop.right (h : Drop τ x y) (u : d+1/2 ≤ x) :
    5/3*(d+1-x) ≤ d+1-y := by
  obtain ⟨_,i,e⟩ := h
  rcases le_or_gt i d with t|t
  · linarith only [(abs_le.mp e).1,u,show (i:ℝ) ≤ d by exact_mod_cast t]
  have j : (d:ℝ)+1 ≤ i := by exact_mod_cast t
  linarith only [(abs_le.mp e).2,j]

#print axioms Chain.le
#print axioms Chain.split
#print axioms Drop.left
#print axioms Drop.right

end YMCS.Five.Exterior.Slab.AlongTime.Window
