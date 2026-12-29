import EntropyImproved

/-!
# Rational tests with exact comparison of binary entropies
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

open MeasureTheory

open Five.Exterior.LimitRank
variable {δ ε μ D K₀ A₀ : ℝ}
variable {W₁ : Period → ℝ}
open InfiniteBox.Cylinder (Unsplit UniformSeparation crossSection grow_two Flat)
variable {sp : Five.Exterior.Spectrum (rect P)}

lemma rational_cap (n m : ℕ) (u : 0 < n) (w : 0 < m) (p : 0 < H)
    (b : H^(n+m) * (n:ℝ)^n * (m:ℝ)^m ≤ ((n:ℝ)+m)^(n+m)) :
    log H ≤ binary ((n:ℝ)/(n+m)) := by
  have a : 0 < (n:ℝ) := by exact_mod_cast u
  have c : 0 < (m:ℝ) := by exact_mod_cast w
  have q : 0 < (n:ℝ)+m := by positivity
  have j := log_le_log (by positivity) b
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_pow,Nat.cast_add] at j
  rw [binary,show 1-(n:ℝ)/(n+m)=(m:ℝ)/(n+m) by field_simp;ring,
    Real.log_div a.ne' q.ne',Real.log_div c.ne' q.ne']
  field_simp
  linarith only [j]

def Admissible (v H : ℝ) := 1 < H ∧ ∃ x, Cooling x v ∧ log H ≤ binary x

theorem exact_table :
    Admissible 1 (11/9) ∧ Admissible 2 (8/5) ∧ Admissible 3 (7/4) ∧
    Admissible 4 (15/8) ∧ Admissible 8 (49/25) ∧ Admissible 16 (199/100) := by
  obtain ⟨a,b,c,d,e,f⟩ := cooling_table
  refine ⟨⟨by norm_num,_,a,?_⟩,⟨by norm_num,_,b,?_⟩,⟨by norm_num,_,c,?_⟩,
    ⟨by norm_num,_,d,?_⟩,⟨by norm_num,_,e,?_⟩,⟨by norm_num,_,f,?_⟩⟩
  · convert rational_cap 37 2 (H:=11/9) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2; norm_num
  · convert rational_cap 13 3 (H:=8/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2; norm_num
  · convert rational_cap 8 3 (H:=7/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2; norm_num
  · convert rational_cap 27 13 (H:=15/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2; norm_num
  · convert rational_cap 13 9 (H:=49/25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2; norm_num
  · convert rational_cap 6 5 (H:=199/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) using 2; norm_num

#print axioms rational_cap
#print axioms exact_table

end YMCS.Marked.Stress.Time
