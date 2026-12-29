import AspectDrop

/-!
# Summable pressure differences and summable errors have the same threshold
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.AlongTime
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked InfiniteBox
variable {F : Box} {x y z t s K L R ε α μ a b u v w B C : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {l d : ℕ} {S : ℝ}
variable {X Y A : ℕ → ℝ} {f : ℝ → ℝ}
variable {sp : Spectrum F} {V : Spectrum (Stress.rect P)}

lemma error_step (R z : ℝ) (X : ℕ → ℝ) (i : ℕ) :
    27 * drop R X i + error R X z (i+1) = 27 * error R X z i := by
  rw [drop,error,error,fall,later]
  ring

theorem recover (p : 0 < R) (a : Antitone X) (s : Summable (drop R X)) :
    ∃ z, Tendsto X atTop (𝓝 z) ∧ Summable (error R X z) := by
  obtain ⟨z,h,b⟩ := fall_limit p a s
  let V := fun n => (∑' i, drop R X i) - error R X z n
  have t (n) : 0 ≤ error R X z n :=
    mul_nonneg (sub_nonneg.mpr (a.le_of_tendsto h n)) (pow_nonneg (long p n).le _)
  have g (n) : V (n+1) + error R X z n ≤ V n + 27*drop R X n := by
    unfold V
    linarith only [error_step R z X n,t n]
  exact ⟨z,h,(bounded_sum (fun n => sub_nonneg.mpr (b n)) t
    (fun n => mul_nonneg (by norm_num : (0:ℝ) ≤ 27) (drop_nn p a n)) (s.mul_left 27) g).1⟩

theorem recover_iff (p : 0 < R) (a : Antitone X) :
    Summable (drop R X) ↔ ∃ z, Summable (error R X z) := by
  constructor
  · intro s
    obtain ⟨z,_,w⟩ := recover p a s
    exact ⟨z,w⟩
  rintro ⟨z,w⟩
  refine (w.sub (((summable_nat_add_iff 1).mpr w).div_const 27)).congr fun n => ?_
  linarith only [error_step R z X n]

#print axioms error_step
#print axioms recover
#print axioms recover_iff

end YMCS.Five.Exterior.Slab.AlongTime
