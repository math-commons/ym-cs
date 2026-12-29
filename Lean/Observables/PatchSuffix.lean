import PatchInjective

/-!
# A compatible analytic representative for each stationary suffix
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

variable {E : Angles R G}

variable {N : Shape} {d₁ : ℕ} {C₀ a₁ : ℝ}
variable {T : Field N → Field M} {J : Field N → AngleSlot M → ℝ}
variable {v₀ : Axis → ℝ}

open YMCS.Torus.Prediction

variable {J₁ : Field N → AngleSlot (Cells.fine (dilation l d₁) N) → ℝ}
variable {X₁ : Axis → Links (Cells.fine (dilation l d₁) N) (Series (AngleSlot N))}

open YMCS.Ward.Curvature
variable {K₀ : ℝ}

variable {L₀ : Atlas l N}

variable {D₀ q₀ : ℝ}

variable {Y₀ : Field M → ℝ} {β₀ : ℝ}

open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {R₀ : ClassicalLift.Stage (AngleSlot N)} {W₀ : Weight (AngleSlot N →₀ ℕ)}
variable {V₀ : Field N → AngleSlot R₀.M → ℝ}
variable {g₀ : Field N → ℂ} {F₀ G₀ : Series (AngleSlot N)}

variable {R₁ : ℕ → ClassicalLift.Stage (AngleSlot N)}
variable {V₁ : ∀ i, Field N → AngleSlot (R₁ i).M → ℝ}
variable {d₂ : ℕ}


def Suffix (p : Setup l τ k) (Y : Field M → ℝ) (β : ℝ)
    (T : Field N → Field M) (d i : ℕ)
    (S : Field N → Field (Cells.fine (dilation l i) N)) :=
  ∃ (Z : Field (Cells.fine (dilation l i) N) → ℝ)
    (Q : Field (Cells.fine (dilation l i) N) → Field M),
    Arc p Z (β/(l.val:ℝ)^(d-i)) S i ∧ Arc p Y β Q (d-i) ∧ T = Q ∘ S

lemma entire (h : Arc p Y₀ β₀ T d₁) : ∃ S, Suffix p Y₀ β₀ T d₁ d₁ S := by
  have e := h.shape
  subst M
  refine ⟨T,Y₀,id,?_,?_,rfl⟩
  · rw [Nat.sub_self,pow_zero,div_one];exact h
  rw [Nat.sub_self]
  exact Arc.stop _ _

theorem suffix (h : Arc p Y₀ β₀ T d₁) (i : ℕ) (a : i ≤ d₁) :
    ∃ S, Suffix p Y₀ β₀ T d₁ i S := by
  induction h with
  | stop =>
    rw [show i = 0 by omega]
    exact entire (Arc.stop _ _)
  | @cons M N β A P B E C T d edge path ih =>
    rcases eq_or_lt_of_le a with rfl|r
    · exact entire (Arc.cons edge path)
    obtain ⟨S,Z,Q,x,y,z⟩ := ih (by omega)
    refine ⟨S,Z,C ∘ Q,?_,?_,?_⟩
    · rw [show d+1-i = d-i+1 by omega,pow_succ',← div_div]
      exact x
    · rw [show d+1-i = d-i+1 by omega]
      exact Arc.cons edge y
    rw [z];rfl

lemma trivial_arc {Q : Field M → Field M} (h : Arc p Y₀ β₀ Q 0) : Q = id := by
  cases h
  rfl

lemma suffix_end {T S : Field N → Field (Cells.fine (dilation l d₁) N)}
    {Y : Field (Cells.fine (dilation l d₁) N) → ℝ}
    (h : Suffix p Y β₀ T d₁ d₁ S) : T = S := by
  obtain ⟨Z,Q,_,q,t⟩ := h
  rw [Nat.sub_self] at q
  rw [trivial_arc q] at t
  exact t

#print axioms entire
#print axioms suffix
#print axioms trivial_arc
#print axioms suffix_end

end YMCS.Marked.XJ.Match.Compatible.LocalLift
