import TorusStressSoundOpen
/-! When no shape has a signal the ground count is constant and every fixed-shape heat trace has just one distinct energy. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Five.Exterior Real
variable {X Y Z : ℕ → ℝ} {h : ℝ → ℝ} {V : Region} {w : ℝ × ℝ}
variable {S : Spectrum (rect P)} {d : ℕ}

lemma only_ground (h : HeatList f X) (a : Edge X d) (v : ¬ ∃ j, Excited X j)
    (p : 0 < t) : f t = log d + t * log (X 0) := by
  have b : rest (unitWeight X) d t = 0 := by
    have m (i : ℕ) : unitWeight X (i+d) = 0 := by
      have n : X (i+d) = 0 := le_antisymm (le_of_not_gt fun e =>
        v ⟨_,e,(h.2.1 (Nat.le_add_left d i)).trans_lt a.2.1⟩) (h.1 _)
      simp [unitWeight,n]
    simp [rest,m,zero_rpow p.ne']
  have u := a.split h p
  rw [b,add_zero] at u
  have e := log_mass h (t:=t)
  rw [u] at e
  linarith

def silent (P : Period → ℝ) := ¬ (sounds P).Nonempty

lemma silent.empty (a : silent P) (S : Spectrum (rect P)) (e : w ∈ spatial) :
    ¬ ∃ j, Excited (atShape S w) j := by
  intro m
  exact a ⟨w,e,(signal_iff (S.heat _ _ e.1 e.2) one_pos).mpr m⟩

lemma silent.continuous (a : silent P) (h : Regular P) (S : Spectrum (rect P)) :
    ContinuousOn (groundCount S) spatial := by
  intro w e
  have r : w ∈ stableShapes S := by
    refine ⟨e,1,one_pos,?_⟩
    filter_upwards [spatial_open.mem_nhds e] with z b i j
    exact (a.empty S b ⟨i,j⟩).elim
  exact (tendsto_const_nhds.congr' (((stable_iff h S e).mp r).mono
    fun _ d => d.symm)).mono_left nhdsWithin_le_nhds

lemma silent.count (a : silent P) (h : Regular P) (S : Spectrum (rect P)) (e : w ∈ spatial) :
    groundCount S w = groundCount S (1,1) := by
  have c : IsPreconnected spatial := isPreconnected_Ioi.prod isPreconnected_Ioi
  exact c.constant (a.continuous h S) e ⟨(one_pos : (0:ℝ)<1),(one_pos : (0:ℝ)<1)⟩

end YMCS.Marked.Stress
end
