import TripletBudget

/-!
# One pair of pressure comparisons forces stable thermal rank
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

def Two (F : Box) (r : ℕ) (K : ℝ) :=
  start F K ≤ cap r ∧ K * cost F K ≤ cap r

lemma Budget.wide (b : Budget r K τ N) : 6 ≤ K :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))).trans b.room

lemma Budget.reduce (b : Budget r K τ N) (h : Two F r K) :
    432 * 27^N * cost F K ≤ τ := by
  apply le_of_mul_le_mul_right _ (show 0 < K by linarith only [b.wide])
  linarith only [b.length,mul_le_mul_of_nonneg_left h.2
    (show 0 ≤ (27:ℝ)^N by positivity)]

theorem Budget.certify (b : Budget r K τ N) (p : 0 < g) (a : Candidate g k P)
    (u : 0 < L) (q : 0 < r) (h : Two (box P L) r K) :
    Stable (Stress.rect P) r := by
  obtain ⟨R,y,d,i⟩ := descent p a b.positive u b.room (b.reduce h) h.1
    (h.1.trans_lt b.span)
  have e : Small (box P R) r := by
    refine ⟨le_trans ?_ b.count,?_⟩
    · gcongr
    exact (exp_le_exp.mpr (i.trans b.slack)).trans_eq (exp_log (by positivity))
  have z := actual_stable p a y q e one_pos
    (ready_mono b.exterior (mul_le_mul_of_nonneg_left d (by norm_num))) 0
  rw [show slide P 0 = P by funext x; simp [slide]] at z
  obtain ⟨x,m,w,v,c⟩ := z
  obtain ⟨μ,t,f⟩ := c.fast w (unpriced p a y)
  exact ⟨_,m,w,v,Cylinder.uniform_log (ThermalBound.resize y f) w (div_pos t y)⟩

#print axioms Budget.wide
#print axioms Budget.reduce
#print axioms Budget.certify

end YMCS.Five.Exterior.Slab.AlongTime.Window
