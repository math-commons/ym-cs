import EnergySpatial

/-!
# Change the ordering of four copies from the time cut to the spatial cut
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate NNReal
namespace YMCS.Marked.InfiniteBox.Doubling

variable {K M : Table} {i j a b p q n l r : ℕ} {c C B μ : ℝ}
variable {ι : Type} [Fintype ι] {u : ι → ℝ} {h k : ι → ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {A : CommonTime.Flow E} {φ : StateWord → E} {s t : ℝ≥0} {x y : E}

open Torus
open ThermalBound (Scalar)
open Space Half
open CommonTime (excited invariant Gap)
variable {m : ℕ} {P Q : Plan m} {w : StateWord} {L d e f g : ℝ}
variable {U : Period → E →L[ℂ] E}

abbrev Quad (m : ℕ) := Fin ((m+m)+(m+m))

def changeOrder (m : ℕ) : Quad m → Quad m :=
  Fin.append
    (Fin.append (fun i : Fin m => Fin.castAdd (m+m) (Fin.castAdd m i))
      (fun i : Fin m => Fin.natAdd (m+m) (Fin.natAdd m i)))
    (Fin.append (fun i : Fin m => Fin.castAdd (m+m) (Fin.natAdd m i))
      (fun i : Fin m => Fin.natAdd (m+m) (Fin.castAdd m i)))

lemma onto (m : ℕ) : Function.Surjective (changeOrder m) := by
  intro j
  induction j using Fin.addCases <;> rename_i k <;> induction k using Fin.addCases <;> rename_i i
  · exact ⟨Fin.castAdd (m+m) (Fin.castAdd m i),by simp only [changeOrder,Fin.append_left]⟩
  · exact ⟨Fin.natAdd (m+m) (Fin.castAdd m i),by simp only [changeOrder,Fin.append_right,Fin.append_left]⟩
  · exact ⟨Fin.natAdd (m+m) (Fin.natAdd m i),by simp only [changeOrder,Fin.append_right]⟩
  exact ⟨Fin.castAdd (m+m) (Fin.natAdd m i),by simp only [changeOrder,Fin.append_right,Fin.append_left]⟩

def shuffle (m : ℕ) : Quad m ≃ Quad m :=
  Equiv.ofBijective (changeOrder m) ⟨Finite.injective_iff_surjective.mpr (onto m),onto m⟩

def timeCut (P : Plan m) (L x y u v δ : ℝ) :=
  pair (move (copies P L x y) δ) (copies P L u v)

def offset (L u y δ B : ℝ) := axis 0 L + clock (-(u+B)-(y+δ+B))

def spaceCut (P : Plan m) (L x y u v δ B : ℝ) :=
  Space.joined (slab P B (x+δ+u)) (reflect (slab P B (y+δ+v))) (offset L u y δ B)

lemma labels (P : Plan m) (L x y u v δ B : ℝ) (j : Quad m) :
    (timeCut P L x y u v δ).labels j = (spaceCut P L x y u v δ B).labels (shuffle m j) := by
  change _ = (spaceCut P L x y u v δ B).labels (changeOrder m j)
  induction j using Fin.addCases <;> rename_i k <;> induction k using Fin.addCases <;>
    simp only [changeOrder,timeCut,spaceCut,copies,Space.joined,slab,move,shift,pair,reflect,
      Fin.append_left,Fin.append_right]

lemma positions (P : Plan m) (L x y u v δ B : ℝ) (j : Quad m) :
    (timeCut P L x y u v δ).pos j =
      (shift (spaceCut P L x y u v δ B) (clock (y+δ+B))).pos (shuffle m j) := by
  change _ = (shift (spaceCut P L x y u v δ B) (clock (y+δ+B))).pos (changeOrder m j)
  funext i
  induction j using Fin.addCases <;> rename_i k <;> induction k using Fin.addCases <;>
    simp only [changeOrder,timeCut,spaceCut,copies,Space.joined,slab,move,shift,pair,reflect,
      Fin.append_left,Fin.append_right,Function.comp_apply,offset,Pi.add_apply,clock,negateTime]
  all_goals
    by_cases o : i = 2
    · subst i
      simp only [axis,show (2:Axis) ≠ 0 by decide,↓reduceIte]
      ring
    simp only [o,↓reduceIte] <;> ring

#print axioms onto
#print axioms labels
#print axioms positions

end YMCS.Marked.InfiniteBox.Doubling
