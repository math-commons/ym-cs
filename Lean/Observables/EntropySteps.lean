import EntropyCooling

/-!
# Explicit choices for the time ratio and the binary entropy cap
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

lemma binary_pos (a : 0 < x) (b : x < 1) : 0 < binary x := by
  have p := sub_pos.mpr b
  have q := log_neg p (show 1-x < 1 by linarith)
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg p q).trans (mul_pos_of_neg_of_neg (neg_neg_of_pos a)
    (log_neg a b)))

lemma cooling_nat (n : ℕ) (d : 1/2 < x) (c : x < 1) (p : 1 ≤ n)
    (u : 9 * (1 + ((1-x)/x)^n)^2 ≤ 10) : Cooling x n := by
  refine ⟨d,c,by exact_mod_cast p,?_⟩
  rw [Real.rpow_natCast]
  exact u

theorem cooling_table :
    Cooling (37/39) 1 ∧ Cooling (13/16) 2 ∧ Cooling (8/11) 3 ∧ Cooling (27/40) 4 ∧
    Cooling (13/22) 8 ∧ Cooling (6/11) 16 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa using (cooling_nat 1 (x:=37/39) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · simpa using (cooling_nat 2 (x:=13/16) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · simpa using (cooling_nat 3 (x:=8/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · simpa using (cooling_nat 4 (x:=27/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · simpa using (cooling_nat 8 (x:=13/22) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · simpa using (cooling_nat 16 (x:=6/11) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

lemma cooling_log (a : 1/2 < x) (b : x < 1) (e : 1 ≤ v)
    (q : log 19 ≤ v * log (x/(1-x))) : Cooling x v := by
  refine ⟨a,b,e,?_⟩
  have p : 0 < x := by linarith
  have z := sub_pos.mpr b
  have m : ((1-x)/x)^v ≤ (19:ℝ)⁻¹ := by
    rw [← log_le_log_iff (rpow_pos_of_pos (div_pos z p) v) (by positivity),
      log_rpow (div_pos z p),Real.log_div z.ne' p.ne',log_inv]
    rw [Real.log_div p.ne' z.ne'] at q
    linarith only [q]
  have g := pow_le_pow_left₀ (by positivity) (add_le_add (le_refl (1:ℝ)) m) 2
  linarith only [g]

#print axioms binary_pos
#print axioms cooling_nat
#print axioms cooling_table
#print axioms cooling_log

end YMCS.Marked.Stress.Time
