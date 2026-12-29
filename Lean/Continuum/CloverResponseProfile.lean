import CloverResponseThermal
/-! One continuous pressure profile covers every positive relative coupling, also when it moves with the mesh. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
variable {ι : Type*} {l : Filter ι} {r : ι → Mesh 1} {d : ι → ℝ}

def Profile (k : ℤ) (P : Period → ℝ) :=
  ContinuousOn P sizes ∧ ∀ L ∈ sizes,
    Tendsto (fun r => balance r k 1) (approach thermalNode L) (𝓝 (P L))

theorem profile_exists (k : ℤ) : ∃ P, Profile k P := by
  obtain ⟨f,c,y⟩ := YMCS.Descent.unmarked k one_pos one_pos
  refine ⟨fun L => Real.log (f L).re,?_,?_⟩
  · exact (Complex.continuous_re.comp_continuousOn c.1).log (fun L h => (y L h).2.ne')
  intro L b
  have h := (c.2 L b).2
  refine ((Complex.continuous_re.continuousAt.tendsto.comp h).log (y L b).2.ne').congr ?_
  intro x
  rw [balance_eq x k one_pos,inv_one]
  rfl

def pressure (P : Period → ℝ) (L : Period) (t : ℝ) :=
  P (fun j => L j / t) - (∏ j, L j) * P (fun _ => 1 / t)

lemma pressure_cont {P : Period → ℝ} (c : ContinuousOn P sizes) (h : L ∈ sizes)
    (p : 0 < t) : ContinuousAt (pressure P L) t := by
  have v (M : Period) (a : M ∈ sizes) : ContinuousAt (fun x => P (fun j => M j/x)) t := by
    have b : Tendsto (fun x => fun j => M j/x) (𝓝 t) (𝓝[sizes] fun j => M j/t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr fun j =>
        tendsto_const_nhds.div tendsto_id p.ne',?_⟩
      filter_upwards [lt_mem_nhds p] with x q j
      exact div_pos (a j) q
    exact (c _ (show (fun j => M j/t) ∈ sizes from fun j => div_pos (a j) p)).tendsto.comp b
  exact (v L h).sub (continuousAt_const.mul (v (fun _ => 1) (fun _ => one_pos)))

theorem joint {P : Period → ℝ} (c : Profile k P) (h : L ∈ sizes)
    (w : Tendsto r l (approach thermalNode L)) (p : 0 < t)
    (b : Tendsto d l (𝓝 t)) :
    Tendsto (fun i => balance (r i) k (d i)) l (𝓝 (pressure P L t)) := by
  obtain ⟨g,e⟩ := both_boxes w p b
  have a := (c.2 (fun j => L j/t) (fun j => div_pos (h j) p)).comp g
  have y := (c.2 (fun _ => 1/t) (fun _ => div_pos one_pos p)).comp e
  have s := (relative_volume one_pos L).comp w
  rw [one_pow,div_one] at s
  refine (a.sub (s.mul y)).congr' ?_
  filter_upwards [small_round w p b] with i u
  exact (split_balance (r i) k u.1 u.2).symm

end YMCS.Marked.Replicas
end
