import PatchRoot

/-!
# The cost of normalizing a blend into SU(2)
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {α : Type} {m n q : ℕ} {i j : Color}

variable {R : Family p α} {f g : Scalars R} {A B C D : Blocks R} {U V W Z : Spins R}

variable {K L : Spins R}

variable {G : α → Shape}

variable {x y z : Points G} {P : Fields R G} {b c : Dir}

variable {s t w : List Dir}

variable {ι : Type} [Fintype ι] {z₁ : ι → ℂ} {F₁ : ι → Spins R}

variable {x₁ : Points (nextGrid l G)} {P₁ : Fields R (nextGrid l G)}

variable {a₀ : ℝ}

variable {h : 4 ≤ l.val}

open scoped NNReal YMCS.AbsoluteSeries
variable {M : Shape} {x₀ : Site M} {r : ℝ} {hr : 0 ≤ r}
variable {d₀ z₀ : Series (AngleSlot M)}


lemma real_det {A : Block} {g : SU} {b : Block} (c : g.val = Prediction.choose A b)
    (h : 1/2 ≤ Prediction.size A) : ((A.det.re:ℝ):ℂ) = A.det := by
  have u : (Prediction.size A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have x : (Prediction.size A:ℂ) • g.val = A := by
    rw [c,Prediction.choose,if_pos h,smul_smul,mul_inv_cancel₀ u,one_smul]
  have d := congrArg Matrix.det x
  rw [Matrix.det_smul,(Matrix.mem_specialUnitaryGroup_iff.mp g.property).2,mul_one] at d
  rw [← d,← Complex.ofReal_pow,Complex.ofReal_re]

theorem Fast.unit_cost (m : Fast R 2 (A-1))
    (v : ∀ a U, ∃ b, (V a U).val = Prediction.choose (A a U) b) :
    Holds R 2 (fun a U => (Prediction.size (A a U):ℂ)⁻¹ - 1) := by
  obtain ⟨C,c,w⟩ := m.det_diff
  have t : Tendsto (fun j => C*R.t j^2) R.along (𝓝 0) := by
    simpa using (R.tends.pow 2).const_mul C
  refine ⟨C,c,?_⟩
  filter_upwards [w,m.choose,t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/8))]
    with a y e b
  obtain ⟨d,j,q⟩ := y
  obtain ⟨z,small,eqn⟩ := root_price (j.trans b.le)
  refine ⟨z,small.trans j,fun u h s => ?_⟩
  let W := expPoint p.t u
  have r : 1/2 ≤ Prediction.size (A a W) := e _ ⟨u,h,rfl⟩
  obtain ⟨fallback,f⟩ := v a W
  have d' := real_det f r
  have hz : ‖evaluate (unitPoint u s) z‖ ≤ 1/8 :=
    (Evaluation.contract _ _).trans ((boundNorm _ _).trans ((small.trans j).trans b.le))
  have he := congrArg (evaluate (unitPoint u s)) eqn
  rw [map_mul,map_pow,map_add,map_add,map_one,q u h s,add_sub_cancel] at he
  have hd : 0 < (A a W).det.re := by
    have hr : 0 < Prediction.size (A a W) := by linarith
    exact Real.sqrt_pos.mp hr
  have o := positive_solution _ _ hd hz (by rw [d'];exact he)
  exact eq_sub_of_add_eq (by rw [add_comm];exact o)

theorem Chosen.small (u : Chosen z₁ F₁ V) (e : ∑ i, z₁ i = 1)
    (v : ∀ i, CloseToOne R 2 (F₁ i)) : CloseToOne R 2 V := by
  let A := mix z₁ (fun i => embed R (F₁ i))
  have m : Fast R 2 (A-1) := by
    unfold A
    rw [mix_sub e]
    exact fast_mix _ (fun i => (v i).at)
  have k : Fast R 0 A := by
    simpa using (m.weaken (by decide : 0 ≤ 2)).add (fast_one R)
  have t := ((m.unit_cost (V:=V) u).factor.right k).add m
  show Fast R 2 (embed R V - 1)
  apply t.congr
  filter_upwards [m.choose] with a y W h
  obtain ⟨b,c⟩ := u a W
  change ((Prediction.size (A a W):ℂ)⁻¹ - 1) • (1:Block) * A a W +
    (A a W-1) = (V a W).val - 1
  rw [c,Prediction.choose,if_pos (y W h),Matrix.smul_mul,one_mul,sub_smul,one_smul]
  abel

theorem SmoothPatch.coarse_small (u : SmoothPatch x₁ P₁) : SmallCoarse x₁ P₁ := by
  intro y e i
  apply (predicted P₁ y i).small (Cells.grid l (fun _ => 1)).sum
  intro j
  exact u.word ((to_corner x₁).trans (e.corners l)) _

#print axioms real_det
#print axioms Fast.unit_cost
#print axioms Chosen.small
#print axioms SmoothPatch.coarse_small

end YMCS.Marked.XJ.Match.Compatible.LocalLift
