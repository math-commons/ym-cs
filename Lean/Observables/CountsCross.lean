import CountsThermal

/-!
# Crossed integer time and space powers with the spectator held fixed
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Counts
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Slab.AlongTime.Lattice (density_bounds)
open Stress (TwoStep leafLog bareList bare_valid unitWeight normalize_sum)
variable {β ε α B C L R η μ z M : ℝ} {k : ℤ} {l d : ℕ}
variable {n j m t s x y a b c i r h K : ℕ}
variable {X D Y : ℕ → ℝ} {P : Period → ℝ} {q : Mesh 1}
variable {G : ℕ → ℕ → ℝ}

structure Cuts where
  F : ℕ → ℕ → ℝ
  W : ℕ → ℕ → ℝ
  D : ℕ → ℕ → ℝ
  row : ∀ s, TwoStep (fun m => F m s) (W s)
  col : ∀ m, TwoStep (F m) (D m)

variable (V : Cuts)

def anchor (t : ℕ) := V.D t 0

def node (t m i : ℕ) := V.D (m*t) i / anchor V t ^ m

def val (t s m : ℕ) := exp (V.F (m*t) s) / (anchor V t ^ m)^s

def pay (t s : ℕ) := V.W s 0 ^ t / anchor V t ^ s

lemma pos (t : ℕ) : 0 < anchor V t := (V.col t).top

lemma pay_pos (t s : ℕ) : 0 < pay V t s :=
  div_pos (pow_pos (V.row s).top t) (pow_pos (pos V t) s)

lemma series (t m : ℕ) (p : 2 ≤ s) :
    HasSum (fun i => node V t m i ^ s) (val V t s m) := by
  simpa only [node,div_pow,val] using! ((V.col (m*t)).2.2 s p).div_const ((anchor V t ^ m)^s)

lemma normalize (s : ℕ) (p : 2 ≤ t) (k : 0 < m) :
    val V t s m = pay V t s ^ m * moments (weights (V.W s) t) m := by
  have a := (V.row s).top
  have b := pos V t
  rw [moment (V.row s) p k,pay,val,div_pow,← pow_mul,← pow_mul,← pow_mul,
    mul_comm s m]
  field_simp

lemma top (p : 2 ≤ t) (k : 0 < m) :
    V.D (m*t) 0 ≤ anchor V t ^ m := by
  rw [← log_le_log_iff (V.col _).top (pow_pos (pos V t) _),log_pow]
  refine le_of_tendsto_of_tendsto (discrete_time (V.col (m*t)))
    ((discrete_time (V.col t)).const_mul (m:ℝ)) ?_
  filter_upwards with n
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (copies (V.row n) p k) (Nat.cast_nonneg _)

lemma node_range (p : 2 ≤ t) (k : 0 < m) (i : ℕ) :
    node V t m i ∈ Set.Icc (0:ℝ) 1 := by
  have d := V.col (m*t)
  exact ⟨div_nonneg (d.1 i) (pow_pos (pos V t) _).le,(div_le_one (pow_pos (pos V t) _)).mpr
    ((d.2.1 (Nat.zero_le i)).trans (top V p k))⟩

#print axioms pos
#print axioms pay_pos
#print axioms series
#print axioms normalize
#print axioms top
#print axioms node_range

end YMCS.Five.Exterior.Counts
