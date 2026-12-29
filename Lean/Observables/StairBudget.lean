import StairFailure

/-!
# A smaller sufficient aspect ratio for all rank ceilings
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

structure Shorter (r : ℕ) (K τ : ℝ) (M : ℕ) : Prop where
  positive : 0 < τ
  slack : cap r + τ ≤ log ((r:ℝ)+1/4)
  count : 128*τ*((r:ℝ)+1) ≤ 1
  exterior : ready r 1 (3440*τ)
  gain : 1 < (5/3)^M*τ
  room : 6*3^(span r M) ≤ K
  length : 2048*((r:ℝ)+1)*27^(span r M)*cap r ≤ τ*K

lemma Shorter.wide (b : Shorter r K τ M) : 6 ≤ K :=
  (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num))).trans b.room

lemma Shorter.find (b : Shorter r K τ M) (q : 0 < r) (p : 0 < g) (a : Candidate g k P)
    (u : 0 < L) (h : K ≤ H)
    (v : start (box P L) H ≤ cap r) (w : K*cost (box P L) H ≤ cap r) :
    Success P r τ := by
  by_contra f
  have t : 2048*((r:ℝ)+1)*27^(span r M)*cost (box P L) H ≤ τ := by
    apply le_of_mul_le_mul_right _ (show 0 < K by linarith only [b.wide])
    linarith only [b.length,mul_le_mul_of_nonneg_left w
      (show 0 ≤ 2048*((r:ℝ)+1)*27^(span r M) by positivity)]
  obtain ⟨y,i,s⟩ := failure p a b.positive f u (b.room.trans h) v t
  exact impossible s b.positive b.gain q ((exp_le_exp.mpr v).trans_eq
    (exp_log (by positivity))) i

theorem Shorter.stable (b : Shorter r K τ M) (q : 0 < r) (p : 0 < g) (a : Candidate g k P)
    (u : 0 < L) (h : K ≤ H)
    (v : start (box P L) H ≤ cap r) (w : K*cost (box P L) H ≤ cap r) :
    Stable (Stress.rect P) r := by
  obtain ⟨R,i,d,m⟩ := b.find q p a u h v w
  have e : Small (box P R) r := by
    refine ⟨le_trans ?_ b.count,?_⟩
    · gcongr
    exact (exp_le_exp.mpr (m.trans b.slack)).trans_eq (exp_log (by positivity))
  have z := actual_stable p a i q e one_pos
    (ready_mono b.exterior (mul_le_mul_of_nonneg_left d (by norm_num))) 0
  rw [show slide P 0 = P by funext x; simp [slide]] at z
  obtain ⟨x,m,w,v,c⟩ := z
  obtain ⟨μ,t,f⟩ := c.fast w (unpriced p a i)
  exact ⟨_,m,w,v,Cylinder.uniform_log (ThermalBound.resize i f) w (div_pos t i)⟩

#print axioms Shorter.wide
#print axioms Shorter.find
#print axioms Shorter.stable

end YMCS.Five.Exterior.Slab.AlongTime.Window
