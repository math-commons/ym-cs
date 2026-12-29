import LevelRank
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section

variable {p q u v t x y r : ℝ} {i j m n : ℕ} {f g : ℝ → ℝ} {X Y : ℕ → ℝ}

def MeshSpectrum (f : ℝ → ℝ) :=
  ∀ t : ℝ, 0 < t → AxisTrace (fun n => f (n*t))

lemma MeshSpectrum.sub (u : MeshSpectrum f) (r : ℝ) :
    MeshSpectrum (fun t => f t - t*r) := by
  intro t h w
  have e := u t h (t*r+w)
  convert e using 1
  funext n
  congr 1
  ring

def scaleTime (i n : ℕ) := (n:ℝ) / ((i:ℝ)+1)

def Frame (f : ℝ → ℝ) (i : ℕ) (X : ℕ → ℝ) :=
  (∀ j, 0 ≤ X j) ∧ (∀ j, X j ≤ 1) ∧ Antitone X ∧
  ∀ n : ℕ, 0 < n → n ≤ (i+1)^2 → Summable (fun j => X j ^ scaleTime i n) ∧
    dist (∑' j, X j ^ scaleTime i n) (exp (f (scaleTime i n))) ≤ 1/((i:ℝ)+1)

lemma mesh_rank (h : 0 ≤ x) (i n : ℕ) :
    (x^(i+1))^scaleTime i n = x^n := by
  rw [← rpow_natCast_mul h,scaleTime,Nat.cast_add,Nat.cast_one,
    mul_div_cancel₀ _ (by positivity),rpow_natCast]

lemma Padded.rank {z : ℕ → ℝ} (a : Padded z X) (n : ℕ) (h : 0 < n) (j : ℕ) :
    X j ^ n ≤ z n := by
  have e := a.2.2 n h
  rw [← e.tsum_eq]
  exact e.summable.le_tsum _ (fun k _ => pow_nonneg (a.1 k) _)

end
end YMCS.Torus.ShortTrace
