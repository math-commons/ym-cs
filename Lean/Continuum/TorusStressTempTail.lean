import TorusStressScaleBack
/-! The whole normalized tail converges at every fixed positive time. Express its continuum limit in the earlier pressure convention. -/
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

theorem tail_limit (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (p : 0 < t) (r : 0 < x) (s : 0 < y) (d : ℕ) :
    Tendsto (fun q => rawTail k q d (q.sides 2).val) (cutFilter x y t)
      (𝓝 (rest (unitWeight (S.L x y)) d t)) := by
  have a := initial_limit f S p r s
  have b := tendsto_finsetSum (range d) (fun i _ => ratio_limit f S p r s i)
  have h := S.heat x y r s
  have z := (relative_list h).sides d p
  rw [← mass_log h] at z
  have c := a.sub b
  unfold slice at c
  rw [← z,add_sub_cancel_left] at c
  refine c.congr fun q => ?_
  change rawMass k q (q.sides 2).val -
    (∑ i ∈ range d, unitWeight (direct k q) i ^ (q.sides 2).val) = _
  rw [← raw_split k q d (q.counts 2),add_sub_cancel_left]

lemma weight_quotient (S : Spectrum (rect P)) (t x y z : ℝ) (i : ℕ) (r : 0 < x)
    (s : 0 < y) :
    unitWeight (S.L x y) i ^ t = LimitRank.weights S z t x y i / LimitRank.weights S z t x y 0 := by
  have h := S.heat _ _ r s
  rw [unitWeight,Real.div_rpow (h.1 i) h.top.le,LimitRank.weights,LimitRank.weights,div_div_div_cancel_right₀
    (exp_pos _).ne']

lemma rest_price (S : Spectrum (rect P)) (d : ℕ) (t x y z : ℝ) (r : 0 < x) (s : 0 < y) :
    rest (unitWeight (S.L x y)) d t =
      (∑' i, LimitRank.weights S z t x y (i+d)) / LimitRank.weights S z t x y 0 := by
  rw [rest,← tsum_div_const]
  exact tsum_congr fun i => weight_quotient S t x y z _ r s

end YMCS.Marked.Stress
end
