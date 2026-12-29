import CylRankFixed

/-!
# Reflected positivity on a cylinder for a linear combination of words
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W₀ : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}
open scoped InnerProductSpace NNReal
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : Word S → E}
variable {δ : ℝ} {F₀ : Period → ℝ}

variable {W : Fin m → Word S}

lemma family_form (l : ℕ) (a : ∀ i, Within S (move (W i).data u) H)
    (b : ∀ i, Within S (move (W i).data v) H) (z : Fin m → ℂ) (x y : ℝ) (q : 0 < H) :
    let D := fun t s => quad (family l (words W) (S.period H) t s) z
    x*y*(D u v+D v u) ≤ x^2*D u u + y^2*D v v := by
  let k := fun i : Fin 2 × Fin m => (W i.2).count
  let V : ∀ i, Plan (k i) := fun i => move (W i.2).data (![u,v] i.1)
  have t : ∀ i, Within S (V i) H := by
    rintro ⟨j,i⟩
    fin_cases j
    · exact a i
    · exact b i
  exact two_scalars _ (compress_form _ (fixed_form (s₀:=k) l q V t) z) x y

lemma family_balance (l : ℕ) (a : ∀ i, Within S (move (W i).data u) H)
    (b : ∀ i, Within S (move (W i).data v) H) (t : ℝ) :
    family l (words W) (S.period H) u v = family l (words W) (S.period H) (u+t) (v-t) := by
  funext i j
  have y := translation l ((a i).clear (b j)) (clock t)
  rw [balance] at y
  unfold family words Word.forget
  rw [y]

#print axioms family_form
#print axioms family_balance

end YMCS.Marked.InfiniteBox.Cylinder
