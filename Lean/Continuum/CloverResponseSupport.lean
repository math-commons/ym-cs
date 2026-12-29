import CloverResponseApart
/-! The true transported clover only reads outgoing links in its own region, including at seams. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}

lemma outside_leaf (q : Fine N δ) (p : 0 < δ)
    (a : ∀ z, Near (3*δ) x z → z ∉ S) (U V : Field N) (i j : Axis) (s t : Bool) :
    leaf (refresh S U V) x i j s t = leaf U x i j s t := by
  let y := back x j t
  let z := back y i s
  have e : Near δ x y := stride_back q x j t
  have d : Near (δ+δ) x z := concatenate e (stride_back q y i s)
  have b : y ∉ S := a _ (enlarge e (by linarith))
  have c : z ∉ S := a _ (enlarge d (by linarith))
  have g : clear S z i j :=
    ⟨c,a _ (enlarge (concatenate d (stride q _ i)) (by linarith)),
      a _ (enlarge (concatenate d (stride q _ j)) (by linarith))⟩
  have f : path (refresh S U V) x j t = path U x j t := by
    simp only [path,refresh,if_neg (show back x j t ∉ S from b)]
  have l : path (refresh S U V) y i s = path U y i s := by
    simp only [path,refresh,if_neg (show back y i s ∉ S from c)]
  unfold leaf
  dsimp only
  rw [f,l,off_face g]

theorem outside_Y (q : Fine N δ) (p : 0 < δ) (a : Isolated S (Region (3*δ) x))
    (β : ℝ) (r : Label) : Detached S (fun U => Y β U x r) := by
  intro U V
  have b := outside_leaf (x:=x) q p (fun _ h => other_outside a h) U V
  simp only [Y,clover,b]

theorem outside_Q (q : Fine N δ) (p : 0 < δ) (e : Isolated S (Region (3*δ) x))
    (a β : ℝ) (k : ℤ) (r : Label) : Detached S (localQ a β k r x) := by
  intro U V
  have b := outside_Y q p e β r U V
  simp only [localQ,b]

end YMCS.Marked.Replicas
end
