import CompactChart
open Matrix Filter Finset
open scoped Topology ComplexConjugate
namespace YMCS.Torus.Vacuum
open Prediction
noncomputable section
variable {M : Shape} {l : ℕ+}

lemma zero_of_jet {U : ℝ → Field M} {v : Tangent M} (h : atIdentity U v) :
    U 0 = 1 := funext fun e => Subtype.ext (h e).1

lemma identity_limit {U : ℝ → Field M} {v : Tangent M} (h : atIdentity U v) :
    Tendsto U (𝓝 0) (𝓝 1) := by
  rw [← zero_of_jet h,tendsto_pi_nhds]
  intro e
  rw [tendsto_subtype_rng]
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_pi_nhds.mpr fun j => ((h e).2 i j).continuousAt.tendsto

lemma line_direction {x : ℝ → Axis → ℝ} {v : Axis → ℝ}
    (hx : x 0 = 0) (hd : ∀ i, HasDerivAt (fun t => x t i) (v i) 0) :
    Jet (fun t => line (x t) 1) (algebra v) := by
  have a := (hd 0).ofReal_comp.const_mul Complex.I
  have b := (hd 1).ofReal_comp
  have c := (hd 2).ofReal_comp.const_mul Complex.I
  constructor
  · simp only [hx]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [line,algebra]
  · intro i j
    fin_cases i <;> fin_cases j
    · simpa [line,algebra] using a.const_add 1
    · simp [line,algebra]; exact b.add c
    · simp [line,algebra]; exact b.neg.add c
    · simpa [line,algebra] using a.neg.const_add 1

theorem lift_jet {x : ℝ → Space M} {v : Space M}
    (hx : x 0 = 0) (hd : HasDerivAt x v 0) :
    atIdentity (fun t => lift (x t)) (vel v) := by
  intro e
  refine Prediction.normalize (line_direction (x := fun t => x t e)
    (congrFun hx e) ?_) (trace_algebra (v e)) (fun _ => (1:SU).val)
  intro i
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd e) i

theorem rescale {U : ℝ → Field M} {v : Tangent M} (h : atIdentity U v)
    {f : ℝ → ℝ} {c : ℝ} (h0 : f 0 = 0) (hd : HasDerivAt f c 0) :
    atIdentity (U ∘ f) (c • v) := by
  intro e
  refine ⟨by simp only [Function.comp_apply, h0]; exact (h e).1, fun i j => ?_⟩
  have h' : HasDerivAt (fun t => (U t e).val i j) (v e i j) (f 0) := h0.symm ▸ (h e).2 i j
  exact h'.scomp 0 hd

lemma const_jet (M : Shape) : atIdentity (fun _ => (1:Field M)) 0 :=
  fun _ => ⟨rfl,fun _ _ => hasDerivAt_const _ _⟩

theorem tree_sequence {U : ℝ → Field (Cells.fine l M)} {v : Tangent (Cells.fine l M)}
    (h : atIdentity U v) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝[≠] 0))
    (ht : ∀ᶠ n in atTop, OnTree l M (U (s n))) (i : Axis) :
    (Cells.grid l M).slice (components v i) := by
  intro x
  let y := Cells.start l (Cells.parent l M x)
  let w := Cells.tree l M x
  have e := transport h y w
  have z : linear v y w = 0 := by
    ext a b
    have d := (hasDerivAt_iff_tendsto_slope_zero.mp (e.2 a b)).comp hs
    apply tendsto_nhds_unique d
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht] with n hn
    simp only [Function.comp_apply,zero_add,e.1]
    change 0 = (s n)⁻¹ • ((frame l M (U (s n)) x).val a b - (1:Block) a b)
    rw [hn x,show (1:SU).val = (1:Block) from rfl, sub_self,smul_zero]
  change TreeQuotient.path (d (Cells.fine l M)) (components v i) y w = _
  rw [← color_path,z]
  simp [color]

end
end YMCS.Torus.Vacuum
