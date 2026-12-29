import TripleBaseSpatial

/-!
# The long time is a free parameter beyond a fixed rank-dependent length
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

theorem Budget.long (b : Budget r K τ N) (p : 0 < g) (a : Candidate g k P)
    (u : 0 < L) (q : 0 < r) (v : K ≤ H) (w : total (box P L) K H ≤ cap r) :
    Stable (Stress.rect P) r := by
  have t := b.wide
  have h := controls (unpriced p a u) (by linarith : 1 ≤ K) (by linarith : 3 ≤ H)
  have y : 432 * 27^N * cost (box P L) H ≤ τ := by
    apply le_of_mul_le_mul_right _ (show 0 < K by linarith)
    linarith only [b.length,mul_le_mul_of_nonneg_left (h.2.trans w)
      (show 0 ≤ (27:ℝ)^N by positivity)]
  obtain ⟨R,i,d,m⟩ := descent p a b.positive u (b.room.trans v) y (h.1.trans w)
    ((h.1.trans w).trans_lt b.span)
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

lemma total_eq (P : Period → ℝ) (K H L z : ℝ) (p : 0 < H) :
    total (box P L) K H = cubeValue P z L - extra P z H L/H +
      coefficient K * ((extra P z H L - LimitRank.excess (Stress.rect P) z
        (H*L) (3*L) (3*L)/9)/H) := by
  simp only [total,strip,spread,cubeValue,extra,LimitRank.excess,box,one_mul,Stress.rect]
  field_simp
  ring

#print axioms Budget.long
#print axioms total_eq

end YMCS.Five.Exterior.Slab.AlongTime.Window
