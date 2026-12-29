import StairSpan

/-!
# Failure of the five-box test gives a chain of unsuccessful steps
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

def Success (P : Period → ℝ) (r : ℕ) (τ : ℝ) :=
  ∃ R, 0 < R ∧ delta (box P R) ≤ τ ∧ logB (box P R) ≤ cap r + τ

theorem failure (p : 0 < g) (a : Candidate g k P) (e : 0 < τ)
    (f : ¬ Success P r τ) (u : 0 < L) (v : 6 * 3^n ≤ K)
    (b : start (box P L) K ≤ cap r)
    (w : 2048*((r:ℝ)+1)*27^n*cost (box P L) K ≤ τ) :
    ∃ y, 1 ≤ y ∧ Chain τ n (exp (start (box P L) K)) y := by
  have h := unpriced p a u
  have i : 6 ≤ K := le_trans (le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (by norm_num))) v
  have j : 1 ≤ K := by linarith
  induction n generalizing L K with
  | zero => exact ⟨_,one_le_exp_iff.mpr (start_nn h j),rfl⟩
  | succ n ih =>
    have c := cost_nn h j
    have t : 2048*((r:ℝ)+1)*cost (box P L) K ≤ τ := by
      have m : (1:ℝ) ≤ 27^(n+1) := one_le_pow₀ (by norm_num)
      linarith only [w,mul_le_mul_of_nonneg_right m
        (show 0 ≤ 2048*((r:ℝ)+1)*cost (box P L) K by positivity)]
    have d : 432*cost (box P L) K ≤ τ := by
      linarith only [t,c,mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) c]
    have y : τ/2 < start (box P L) K - diff (box P L) K 3 3 3 := by
      by_contra! g
      exact f ⟨L,u,collapse h i e b d g⟩
    have o : 0 < K := by linarith
    have s : 6 * 3^n ≤ K/3 := by rw [pow_succ] at v;linarith only [v]
    have m : start (box P (3*L)) (K/3) ≤ cap r := by
      rw [fixed_ref _ _ o]
      linarith only [y,b,e]
    have z : 2048*((r:ℝ)+1)*27^n*cost (box P (3*L)) (K/3) ≤ τ := by
      rw [pow_succ] at w
      linarith only [w,mul_le_mul_of_nonneg_left (enlarge h o)
        (show 0 ≤ 2048*((r:ℝ)+1)*27^n by positivity)]
    obtain ⟨x,q,l⟩ := ih (L:=3*L) (K:=K/3) (by positivity) s m z
      (unpriced p a (by positivity)) (by linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=n)])
      (by linarith)
    rw [fixed_ref _ _ o] at l
    exact ⟨x,q,_,drop_cube h i e b t y,l⟩

#print axioms failure

end YMCS.Five.Exterior.Slab.AlongTime.Window
