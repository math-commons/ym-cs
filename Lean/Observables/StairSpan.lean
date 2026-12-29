import StairHalves

/-!
# A finite descent from rank ceiling r is logarithmic in the reciprocal tolerance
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

def span (r M : ℕ) := (2*(r-1)+1)*(M+1)

lemma span_next (q : 0 < r) : span (r+1) M = (M+1) + ((M+1) + span r M) := by
  have w : 2*((r+1)-1)+1 = 1+(1+(2*(r-1)+1)) := by omega
  simp only [span,w,add_mul,one_mul]

theorem Chain.bound (h : Chain τ (span r M) x y) (p : 0 < τ)
    (a : 1 < (5/3)^M*τ) (q : 0 < r) (v : x ≤ r+1/2) : y < 1 := by
  induction r generalizing x with
  | zero => omega
  | succ r ih =>
    by_cases i : 0 < r
    · rw [span_next i] at h
      obtain ⟨z,b,t⟩ := h.split
      obtain ⟨w,f,s⟩ := t.split
      have j := b.cross_left p a v
      rw [Nat.cast_add,Nat.cast_one] at j
      exact ih s i (f.cross_right p a j.le).le
    have e : r = 0 := by omega
    subst r
    rw [show span (0+1) M = M+1 by simp [span]] at h
    simpa only [Nat.cast_zero,Nat.cast_one,Nat.cast_add,zero_add] using h.cross_left p a v

lemma impossible (h : Chain τ (span r M) x y) (p : 0 < τ) (a : 1 < (5/3)^M*τ)
    (q : 0 < r) (v : x ≤ r+1/8) (u : 1 ≤ y) : False :=
  (h.bound p a q (by linarith)).not_ge u

#print axioms span_next
#print axioms Chain.bound
#print axioms impossible

end YMCS.Five.Exterior.Slab.AlongTime.Window
