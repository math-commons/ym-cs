import WardTail

namespace YMCS.Ward
open Finset Metric
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Filter
open scoped Topology
variable {X J : Type*} (F : Series X) (A : X → Series J) {d : ℕ}

variable [Fintype X] {R : Type*} {l : Filter R} {s : R → ℝ} {B : R → X → Series J}

lemma bounded (ha : Tendsto B l (𝓝 A)) (hs : Tendsto s l (𝓝 0)) :
    ∀ᶠ x in l, ‖B x‖ ≤ ‖A‖+1 ∧ |s x| * (‖A‖+1) ≤ 1 := by
  have h : Tendsto (fun x => |s x| * (‖A‖+1)) l (𝓝 0) := by
    simpa using hs.abs.mul_const (‖A‖+1)
  exact (ha.norm.eventually (ge_mem_nhds (by linarith : ‖A‖ < ‖A‖+1))).and
    (h.eventually (ge_mem_nhds zero_lt_one))

omit [Fintype X] in
lemma word_limit (ha : Tendsto B l (𝓝 A)) (m : X →₀ ℕ) :
    Tendsto (fun x => block F (B x) m) l (𝓝 (block F A m)) :=
  tendsto_const_nhds.mul (tendsto_finsetProd (slots m) (f := fun i x => B x i.1)
    (a := fun i => A i.1) (fun i _ => tendsto_pi_nhds.mp ha i.1))

lemma coefficients (ha : Tendsto B l (𝓝 A)) (hs : Tendsto s l (𝓝 0)) (d : ℕ) :
    Tendsto (fun x => rest F (B x) d (s x)) l (𝓝 (jet F A d)) := by
  rw [← scaled_zero]
  refine tendsto_tsum_of_dominated_convergence
    ((absolute F).1.mul_right ((‖A‖+1)^d)) ?_ ?_
  · intro m
    simp only [scaled]
    split
    · exact (hs.pow _).smul (word_limit F A ha m)
    · exact tendsto_const_nhds
  · filter_upwards [bounded A ha hs] with x hx
    exact bound F (B x) hx.1 hx.2

lemma jet_limit (ha : Tendsto B l (𝓝 A)) (d : ℕ) :
    Tendsto (fun x => jet F (B x) d) l (𝓝 (jet F A d)) := by
  simpa only [scaled_zero] using coefficients F A ha
    (tendsto_const_nhds (x := (0:ℝ))) d

theorem has {s : ℝ} (h : |s| * ‖A‖ ≤ 1) (d : ℕ) :
    HasSum (scaled F A d s) (rest F A d s) :=
  (((absolute F).1.mul_right (‖A‖^d)).of_norm_bounded
    (bound F A le_rfl h)).hasSum

theorem reduce {s : ℝ} (h : |s| * ‖A‖ ≤ 1) (d : ℕ) :
    rest F A d s = jet F A d + s • rest F A (d+1) s := by
  refine (has F A h d).unique (((finite F A d).add
    ((has F A h (d+1)).const_smul s)).congr_fun ?_)
  intro m
  by_cases eq : (slots m).card = d
  · simp [homogeneous,scaled,eq]
  by_cases hd : d ≤ (slots m).card
  · have h' : d+1 ≤ (slots m).card := by omega
    simp only [homogeneous,scaled,if_neg eq,if_pos hd,if_pos h',zero_add,smul_smul]
    rw [show (slots m).card-d = (slots m).card-(d+1)+1 by omega,pow_succ']
  · have h' : ¬ d+1 ≤ (slots m).card := by omega
    simp [homogeneous,scaled,eq,hd,h']

end
end YMCS.Ward
