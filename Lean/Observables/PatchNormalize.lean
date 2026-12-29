import PatchMix

/-!
# The normalization correction is quadratic in the spread of the paths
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


def Chosen (z : ι → ℂ) (P : ι → Spins R) (V : Spins R) :=
  ∀ a W, ∃ fallback : Block, (V a W).val =
    Prediction.choose (mix z (fun i => embed R (P i)) a W) fallback

lemma fast_scalar_part (h : Holds R n (traceOn A))
    (q : ∀ᶠ a in R.along, ∀ V, InPatch p V → ∃ c : ℂ, A a V = c • (1:Block)) :
    Fast R n A := by
  refine (h.factor.scale (1/2)).congr ?_
  filter_upwards [q] with j e V z
  obtain ⟨c,t⟩ := e V z
  change (1/2:ℂ) • ((A j V).trace • (1:Block)) = A j V
  rw [t,Matrix.trace_smul,show (1:Block).trace = 1+1 by norm_num,smul_smul]
  congr 1
  ring

lemma Chosen.real (y : Chosen z₁ F₁ V)
    (m : Fast R 2 (mix z₁ (fun i => embed R (F₁ i))-1)) :
    ∀ᶠ a in R.along, ∀ W, InPatch p W →
      ∃ c : ℂ, (mix z₁ (fun i => embed R (F₁ i))*embed R V⁻¹ - 1) a W = c • (1:Block) := by
  filter_upwards [m.choose] with a h W q
  let A := mix z₁ (fun i => embed R (F₁ i)) a W
  have t : 1/2 ≤ Prediction.size A := h W q
  have u : (Prediction.size A:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  obtain ⟨b,r⟩ := y a W
  have x : (Prediction.size A:ℂ) • (V a W).val = A := by
    rw [r,Prediction.choose,if_pos t,smul_smul,mul_inv_cancel₀ u,one_smul]
  have w : (V a W).val * ((V a W)⁻¹).val = 1 :=
    congrArg Subtype.val (mul_inv_cancel (V a W))
  refine ⟨(Prediction.size A:ℂ)-1,?_⟩
  change A * ((V a W)⁻¹).val - 1 = _
  conv => lhs;lhs;lhs;rw [← x]
  rw [Matrix.smul_mul,w,sub_smul,one_smul]

lemma mix_trace (e : ∑ i, z₁ i = 1) (h : ∀ i, CloseToOne R n (F₁ i)) :
    Holds R (n+n) (traceOn (mix z₁ (fun i => embed R (F₁ i))-1)) := by
  rw [mix_sub e,show traceOn (mix z₁ (fun i => embed R (F₁ i) - 1)) =
      ∑ i, scalar R (z₁ i) * traceOn (embed R (F₁ i) - 1) from ?_]
  · exact holds_sum _ (fun i _ => (h i).trace.scale _)
  funext a W
  simp [traceOn,scalar,mix,Finset.sum_apply,Matrix.trace_sum,Matrix.trace_smul]

theorem Chosen.quadratic (y : Chosen z₁ F₁ V) (e : ∑ i, z₁ i = 1)
    (u : ∀ i, CloseToOne R 2 (F₁ i)) (v : CloseToOne R 2 V)
    (g : ∀ i, Agrees R n (F₁ i) V) :
    Fast R (n+n) (mix z₁ (fun i => embed R (F₁ i)) - embed R V) := by
  have h : Fast R 2 (mix z₁ (fun i => embed R (F₁ i))-1) := by
    rw [mix_sub e]
    exact fast_mix _ (fun i => (u i).at)
  have t (i) : CloseToOne R n (F₁ i*V⁻¹) := by
    have r := (g i).right v.inv
    rw [mul_inv_cancel] at r
    exact r
  have w := mix_trace e t
  simp only [map_mul,← mix_right] at w
  have r := (fast_scalar_part w (y.real h)).right v.bounded
  simpa only [sub_mul,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one,one_mul] using r

#print axioms fast_scalar_part
#print axioms Chosen.real
#print axioms mix_trace
#print axioms Chosen.quadratic

end YMCS.Marked.XJ.Match.Compatible.LocalLift
