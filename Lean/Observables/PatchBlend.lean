import PatchNormalize

/-!
# Opposite sides of a square carry the same leading change of link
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


variable {W₁ : ι → Spins R}

lemma mix_near (e : ∑ i, z₁ i = 1) (h : ∀ i, Agrees R n (F₁ i) U) :
    Fast R n (mix z₁ (fun i => embed R (F₁ i)) - embed R U) := by
  rw [mix_sub e]
  exact fast_mix _ (fun i => h i)

lemma WithFlux.coarse (x : WithFlux R K U V) : Agrees R 4 U V := by
  refine (x.eq.weaken (by decide : 4 ≤ 5)).trans ?_
  simpa only [one_mul] using Agrees.right x.small x.second

lemma Chosen.near_path (y : Chosen z₁ F₁ V) (e : ∑ i, z₁ i = 1)
    (v : CloseToOne R 2 V)
    (w : ∀ i, WithFlux R (W₁ i) (F₁ i) U) :
    Agrees R 4 V U := by
  have b := y.quadratic e (fun i => (w i).first) v
    (fun i => Agrees.trans (w i).first (Agrees.symm v))
  unfold Agrees
  simpa only [sub_sub_sub_cancel_left] using
    (mix_near e (fun i => (w i).coarse)).sub b

lemma Chosen.accurate (y : Chosen z₁ F₁ V) (e : ∑ i, z₁ i = 1)
    (v : CloseToOne R 2 V) (w : ∀ i, WithFlux R (W₁ i) (F₁ i) U) :
    Fast R 5 (mix z₁ (fun i => embed R (F₁ i)) - embed R V) := by
  have a := y.near_path e v w
  exact (y.quadratic e (fun i => (w i).first) v (fun i =>
    (w i).coarse.trans a.symm)).weaken (by decide)

lemma Chosen.residual (y : Chosen z₁ F₁ V) (e : ∑ i, z₁ i = 1)
    (v : CloseToOne R 2 V) (u : CloseToOne R 2 U)
    (w : ∀ i, WithFlux R (W₁ i) (F₁ i) U) :
    Fast R 5 (embed R (V*U⁻¹) - mix z₁ (fun i => embed R (W₁ i))) := by
  have a := (y.accurate e v w).neg.right u.inv.bounded
  rw [neg_sub,sub_mul,mix_right] at a
  have b : Fast R 5 (mix z₁ (fun i => embed R (F₁ i)*embed R U⁻¹) -
      mix z₁ (fun i => embed R (W₁ i))) := by
    rw [mix_diff]
    apply fast_mix
    intro i
    rw [← map_mul]
    exact (w i).relative
  rw [map_mul]
  simpa only [sub_add_sub_cancel] using a.add b

lemma Chosen.transport (y : Chosen z₁ F₁ V) (e : ∑ i, z₁ i = 1)
    (v : CloseToOne R 2 V) (u : CloseToOne R 2 U)
    (w : ∀ i, WithFlux R (W₁ i) (F₁ i) U)
    {F₂ : ι → Spins R} (y' : Chosen z₁ F₂ Z)
    (z : CloseToOne R 2 Z) (t : CloseToOne R 2 W)
    (w' : ∀ i, WithFlux R (W₁ i) (F₂ i) W) :
    WithFlux R (V*U⁻¹) Z W := by
  have a := (y.near_path e v w).right u.inv
  rw [mul_inv_cancel] at a
  apply WithFlux.of_relative a z t
  unfold Agrees
  simpa only [sub_sub_sub_cancel_right] using
    (y'.residual e z t w').sub (y.residual e v u w)

#print axioms mix_near
#print axioms WithFlux.coarse
#print axioms Chosen.near_path
#print axioms Chosen.accurate
#print axioms Chosen.residual
#print axioms Chosen.transport

end YMCS.Marked.XJ.Match.Compatible.LocalLift
