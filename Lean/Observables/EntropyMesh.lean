import EntropySigned

/-!
# From adjacent signed counts to the continuum thermal entropy on a square
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

open Five.Exterior.OneSquare Five.Exterior.OneSquare.Gibbs.Adjacent
open Five.Exterior.Slab.AlongTime.Pressure (size)
variable {R H : ℝ} {k₀ : ℕ} {o : Mesh 1}

def meter (k : ℤ) (o : Mesh 1) :=
  adjacent (bare id k (fun w => size w 0) (fun w => size w 1) o) (size o 2)

def squareEntropy (P : Period → ℝ) (R t : ℝ) :=
  entropy (fun s => rect P s (2*R) (2*R)) (t*R)

lemma meter_limit (a : Regular P) (w : Replicas.Profile k P) (p : 0 < R) (q : 0 < t) :
    Tendsto (meter k) (Thin.meshes 1 R t) (𝓝 (squareEntropy P R t)) := by
  have h : Tendsto thermalNode (Thin.meshes 1 R t)
      (𝓝 ((0:ℝ),ObservationGrid.cell (t*R) (2*R) (2*R))) := by
    have y : 2*R = 2/t*(t*R) := by field_simp
    rw [y]
    exact tendsto_comap
  have f := tendsto_pi_nhds.mp h.snd_nhds
  have z := entropy_signed (Q:=id) (M:=fun w => size w 0) (J:=fun w => size w 1) a w
    h.fst_nhds (show 0 < 2*R by positivity) (show 0 < 2*R by positivity) (f 0) (f 1)
    0 (t*R) (by positivity) (fun w => size w 2) (f 2)
  simp only [pow_zero,one_mul,iteratedDeriv_zero] at z
  exact z

lemma meter_iff (k : ℤ) (o : Mesh 1) (v : 0 < H) :
    AtMesh 1 k o 1 H ↔ meter k o < log H := by
  let m := size o 2
  let Z := value (beta 1 o.a) k (size o 0) (size o 1)
  have u : ∀ n, 0 < Z n := value_pos (Stencil.beta_pos o).le k _ _
  change Z m ^ (m+1) < H^1 * Z (m+1)^m ↔
    log (Z m) - m * (log (Z (m+1)) - log (Z m)) < log H
  rw [pow_one,← log_lt_log_iff (pow_pos (u m) _) (mul_pos v (pow_pos (u (m+1)) _)),
    log_mul v.ne' (pow_pos (u (m+1)) _).ne',log_pow,log_pow,Nat.cast_add,Nat.cast_one]
  constructor <;> intro h <;> linarith

#print axioms meter_limit
#print axioms meter_iff

end YMCS.Marked.Stress.Time
