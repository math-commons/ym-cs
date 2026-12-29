import StairChain

/-!
# A logarithmic number of unsuccessful steps crosses any half-unit interval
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

lemma Chain.left (h : Chain τ n x y) (p : 0 < τ) (u : d ≤ y) (v : x ≤ d+1/2) :
    (5/3)^n*(y-d) ≤ x-d := by
  induction n generalizing x with
  | zero => rw [Chain] at h;simp only [pow_zero,one_mul,h,le_refl]
  | succ n ih =>
    obtain ⟨z,e,t⟩ := h
    have w : z ≤ x := by linarith only [p,e.1]
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih t (w.trans v)) (by norm_num : (0:ℝ) ≤ 5/3)).trans
      (e.left (u.trans ((t.le p).trans w)) v)

lemma Chain.right (h : Chain τ n x y) (p : 0 < τ) (u : d+1/2 ≤ y) :
    (5/3)^n*(d+1-x) ≤ d+1-y := by
  induction n generalizing x with
  | zero => rw [Chain] at h;simp only [pow_zero,one_mul,h,le_refl]
  | succ n ih =>
    obtain ⟨z,e,t⟩ := h
    have w : z ≤ x := by linarith only [p,e.1]
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (e.right (u.trans ((t.le p).trans w))) (by positivity)).trans
      (ih t)

lemma Chain.cross_left (h : Chain τ (M+1) x y) (p : 0 < τ) (a : 1 < (5/3)^M*τ)
    (v : x ≤ d+1/2) : y < d := by
  obtain ⟨z,b,e⟩ := h.split
  obtain ⟨t,w,g⟩ := e
  rw [Chain] at g
  subst t
  by_contra! u
  have c : τ/2 ≤ z-d := by linarith only [w.1,u]
  linarith only [a,v,b.left p (u.trans (show y ≤ z by linarith only [w.1,p])) v,
    mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ (5/3)^M by positivity)]

lemma Chain.cross_right (h : Chain τ (M+1) x y) (p : 0 < τ) (a : 1 < (5/3)^M*τ)
    (v : x ≤ d+1) : y < d+1/2 := by
  obtain ⟨z,b,e⟩ := h
  by_contra! u
  have c : τ/2 ≤ d+1-z := by linarith only [b.1,v]
  linarith only [a,u,e.right p u,mul_le_mul_of_nonneg_left c
    (show (0:ℝ) ≤ (5/3)^M by positivity)]

#print axioms Chain.left
#print axioms Chain.right
#print axioms Chain.cross_left
#print axioms Chain.cross_right

end YMCS.Five.Exterior.Slab.AlongTime.Window
