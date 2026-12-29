import TorusStressTailSharp
/-! Pass the earlier scalar band result from its witness length back to unit physical coordinates. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}
variable {d : ℕ} {μ C : ℝ} {q : Mesh 1} {V : Region}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {s K B : ℝ} {S : Spectrum (rect P)} {r : ℕ}

lemma scale_box (p : 0 < s) (P : Period → ℝ) (t x y : ℝ) :
    Five.box P s (t/s) (x/s) (y/s) = rect P t x y := by
  simp only [Five.box,rect,div_mul_cancel₀ _ p.ne']

lemma rescale_excess (p : 0 < s) (P : Period → ℝ) (z b t x y : ℝ) :
    excess (rect (Torus.ObservationGrid.slide P b)) (z/s^3+b) t x y =
      excess (Five.box P s) z (t/s) (x/s) (y/s) := by
  rw [LimitRank.excess,LimitRank.excess,scale_box p]
  change P (cell t x y) + (t*x*y)*b - _ = P (cell t x y) - _
  ring

lemma rescale_uniform (p : 0 < s) (w : Uniform (Five.box P s) z B) (a : ℝ) :
    Uniform (rect (Torus.ObservationGrid.slide P a)) (z/s^3+a) B := by
  intro K ε e
  have d : Tendsto (fun v : ℝ => v/s) atTop atTop :=
    tendsto_id.atTop_div_const p
  filter_upwards [d.eventually (w K ε e)] with T c t m x n y j
  have h (r : ℝ) (v : r ∈ Set.Icc T (K*T)) : r/s ∈ Set.Icc (T/s) (K*(T/s)) :=
    ⟨div_le_div_of_nonneg_right v.1 p.le,
      by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right v.2 p.le⟩
  rw [rescale_excess p]
  exact c _ (h t m) _ (h x n) _ (h y j)

theorem unit_result (c : Candidate 1 k P) (w : finiteRank P r) :
    Result (rect (relative P 1)) r := by
  obtain ⟨s,p,z,d,μ,u,v,_,a,_⟩ := w
  have i : Stable (rect (relative P 1)) r :=
    ⟨_,d,u,v,rescale_uniform p a (-(P (refPeriod 1)/1^3))⟩
  exact i.result (relative_data c).1.trace

end YMCS.Marked.Stress
end
