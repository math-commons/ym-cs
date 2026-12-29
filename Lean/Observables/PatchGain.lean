import PatchTrial

/-!
# From the ninth power to the physical difference estimate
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


lemma gain (h : 4 ≤ l.val) {C F : ℝ} (c : 0 < C) (f : 0 < F) (d : ℕ) :
    F^4*(C*stepSize l d^9) ≤ C*(l.val*F/l.val^d)^4*(1/2:ℝ)^d := by
  have v := step_pos l d
  have b : F ≤ l.val*F := le_mul_of_one_le_left f.le (by exact_mod_cast l.pos)
  have u : 0 < (l.val:ℝ)^d := by positivity
  calc
    _ = C*(F/l.val^d)^4*stepSize l d := by
      rw [div_eq_mul_inv,← step_sq]
      ring
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right b u.le) _) c.le)
      (step_limit h d) v.le (by positivity)

theorem CloverSmooth.late (v : CloverSmooth p a₀ h) : ∃ C, LateDifference p C a₀ := by
  obtain ⟨C,c,t⟩ := v.rated
  refine ⟨C,?_⟩
  filter_upwards [eventually_comap.mp t] with d b M N Y F T x w f n A P i
  let z : Window p a₀ := ⟨M,N,Y,F,T,d,x,w,f,A i⟩
  have u : Rated p (address N A i) (z.delta (P i)) (C*stepSize l d^9) := b z rfl (P i)
  have j := step_pos l d
  have t := (u.physical (by positivity) F).relax (gain h c f d)
  have e : directDiff l M A P F i ∘ T = fun U => price F*z.delta (P i) U := by
    funext U
    change price (l.val*F) * Torus.Y 1 (T U) (address (Cells.fine l M) A i) (P i) -
      price F * Torus.Y 1 (Vacuum.predict l M (T U)) (address M A i) (P i) =
      price F * ((l.val:ℂ)^4 * Torus.Y 1 (T U) (address (Cells.fine l M) A i) (P i) -
      Torus.Y 1 (Vacuum.predict l M (T U)) (address M A i) (P i))
    unfold price
    push_cast
    ring
  rw [e]
  exact t

#print axioms gain
#print axioms CloverSmooth.late

end YMCS.Marked.XJ.Match.Compatible.LocalLift
