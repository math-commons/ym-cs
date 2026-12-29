import TorusStressAnchor
/-! Integrated contact convergence is interchangeable with integrated mark convergence at the corresponding derivative. -/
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

variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}
open Shell.LocalPhase Cyclic
variable {N : Shape} {β : ℝ}

def contactMean (k : ℤ) (L : Period) (z : ℝ) : Prop :=
  MeanLimit (approach thermalNode L) (fun q => thru (contact q k)) z

def markMean (k : ℤ) (L : Period) (z : ℝ) : Prop :=
  MeanLimit (approach thermalNode L) (fun q => thru (mark q k)) z

lemma pressure_mean (f : Replicas.Profile k P) (h : Regular P) (e : L ∈ sizes) :
    MeanLimit (approach thermalNode L) (fun q => thru (drive q k)) (stress P L 1) := by
  refine ⟨fun t => pressure P L t - pressure P L 1,
    (h.pressure_at e one_pos).sub_const _,?_⟩
  filter_upwards [lt_mem_nhds (show (0:ℝ)<1 from one_pos)] with t p
  exact ((pressure_fixed f e p).sub (pressure_fixed f e one_pos)).congr fun q =>
    (thru_drive q k p).symm

theorem markMean.contact (f : Replicas.Profile k P) (h : Regular P) (e : L ∈ sizes)
    (w : markMean k L z) :
    contactMean k L (-2 * stress P L 1 - 3 * (∏ i, L i) * z) := by
  obtain ⟨A,d,b⟩ := pressure_mean f h e
  obtain ⟨F,g,c⟩ := w
  refine ⟨_,(d.const_mul (-2)).sub (g.const_mul (3*(∏ i, L i))),?_⟩
  filter_upwards [b,c,lt_mem_nhds (show (0:ℝ)<1 from one_pos)] with t u v p
  refine ((u.const_mul (-2)).sub (((vol_limit L).const_mul 3).mul v)).congr fun q => ?_
  rw [thru_drive q k p,← thru_split q k p]
  ring

theorem contactMean.mark (f : Replicas.Profile k P) (h : Regular P) (e : L ∈ sizes)
    (w : contactMean k L z) :
    markMean k L ((-2 * stress P L 1 - z)/(3 * ∏ i, L i)) := by
  obtain ⟨A,d,b⟩ := pressure_mean f h e
  obtain ⟨F,g,c⟩ := w
  refine ⟨_,((d.const_mul (-2)).sub g).div_const _,?_⟩
  filter_upwards [b,c,lt_mem_nhds (show (0:ℝ)<1 from one_pos)] with t u v p
  have a : 0 < ∏ i, L i := prod_pos fun i _ => e i
  refine (((u.const_mul (-2)).sub v).div ((vol_limit L).const_mul 3) (by positivity)).congr
    fun q => ?_
  change (-2 * thru (drive q k) t - thru (Stress.contact q k) t)/(3*∏ i, lengths q i) = _
  rw [thru_drive q k p,← thru_split q k p,add_sub_cancel_right]
  have r := vol_pos q
  exact mul_div_cancel_left₀ _ (by positivity)

end YMCS.Marked.Stress
end
