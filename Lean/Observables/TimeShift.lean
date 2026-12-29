import TimeBound

/-!
# Normalized time powers and an exterior offset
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

def anchored (B : ι → ℕ → ℝ) (N : ι → ℕ) (i : ι) (m : ℕ) :=
  exp (anchor (B i) (N i) m)

lemma unit_powers (h : TwoStep F X) (i : 2 ≤ n) :
    ∃ Y, Units (fun m => exp (anchor F n m)) Y := by
  have z := h.shift (F n/n)
  have u : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have r := z.2.2 n i
  simp only [mul_div_cancel₀ _ u,sub_self,exp_zero] at r
  refine ⟨_,z.1,?_,z.2.2⟩
  intro j
  apply (pow_le_pow_iff_left₀ (z.1 j) zero_le_one (by omega : n ≠ 0)).mp
  rw [one_pow]
  exact le_hasSum r j fun k _ => pow_nonneg (z.1 k) n

def relative (f : ℝ → ℝ) (u t : ℝ) := exp (f t - t*(f u/u))

lemma anchor_limit (a : Fine A l) (w : movingLimit A l B f) (p : 0 < u)
    (h : tracks A l N u) : movingLimit A l (anchored B N) (relative f u) := by
  have y : Tendsto (fun i => A i * N i) l (𝓝 u) := h
  have z := (w u p N h).div y p.ne'
  intro t q M e
  have v : Tendsto (fun i => A i * M i) l (𝓝 t) := e
  refine ((w t q M e).sub (v.mul z)).rexp.congr' ?_
  filter_upwards [many a.2 h p 1] with i r
  have j : 0 < (N i:ℝ) := by exact_mod_cast r
  have k := a.1 i
  simp only [anchored,anchor,Pi.div_apply]
  field_simp

lemma later_limit (w : movingLimit A l B f) (p : 0 < u) (h : tracks A l N u) :
    movingLimit A l (fun i n => B i (N i+n)) (fun t => f (u+t)) := by
  intro t q M e
  apply w _ (add_pos p q) (fun i => N i + M i)
  have y := Tendsto.add h e
  simpa only [tracks,Nat.cast_add,mul_add] using y

lemma Smooth.relative (e : Smooth f) (u : ℝ) : Smooth (Time.relative f u) :=
  fun t p => ((e t p).sub (contDiffAt_id.mul contDiffAt_const)).exp

lemma Smooth.later (e : Smooth f) (q : 0 < u) : Smooth (fun t => f (u+t)) :=
  fun t p => (e _ (add_pos q p)).comp t (contDiffAt_const.add contDiffAt_id)

lemma Units.later (e : Units F X) (n : ℕ) : Positive (fun m => F (n+m)) := by
  refine ⟨X,fun i => X i^n,e.nn,e.le,fun i => pow_nonneg (e.nn i) _,fun m p => ?_⟩
  exact (e.read (n+m) (by omega)).congr_fun fun i => (pow_add (X i) n m).symm

#print axioms unit_powers
#print axioms anchor_limit
#print axioms later_limit
#print axioms Smooth.relative
#print axioms Smooth.later
#print axioms Units.later

end YMCS.Marked.Stress.Time
