import MetricData

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

variable {r : Mode M}

def Along (r : Mode M) (k : Axis) (z : ℂ) := ∀ i, momenta r i = eps k i z

lemma along_zero (M : Shape) (k : Axis) : Along (0 : Mode M) k 0 := by
  intro i
  simp [momenta,freq,eps]

lemma Along.root (h : Along r k z) (l : ℕ+) :
    ∃ p ∈ fiber l r, ∀ i, momenta p i = eps k i z / l.val := by
  obtain ⟨p,e,t⟩ := mem_image.mp (Datum.central_mem l r)
  refine ⟨p,e,?_⟩
  intro i
  rw [← h i,← recover r p e,t]
  have b : idx central i = 0 := by fin_cases i <;> rfl
  simp [momenta,lifted,b]

lemma fold_add (l : ℕ+) (M : Shape) (p a : Mode (fine l M)) :
    foldMode l M (p+a) = foldMode l M p + foldMode l M a := by
  ext
  rfl

theorem shift_sum (q : Mode M) {a : Mode (fine l M)} (ha : a ∈ fiber l r)
    (f : Mode (fine l M) → ℂ) :
    (∑ p ∈ fiber l (q+r), f p) = ∑ p ∈ fiber l q, f (p+a) := by
  have g := (mem_filter.mp ha).2
  symm
  refine sum_bij (fun p _ => p+a) ?_ (fun _ _ _ _ e => add_right_cancel e) ?_ (fun _ _ => rfl)
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _,by rw [fold_add,g,(mem_filter.mp hp).2]⟩
  intro p hp
  refine ⟨p-a,mem_filter.mpr ⟨mem_univ _,?_⟩,sub_add_cancel p a⟩
  apply add_right_cancel (b := r)
  rw [← g,← fold_add,sub_add_cancel,(mem_filter.mp hp).2,g]

lemma shift_char (q : Mode M) {a : Mode (fine l M)} (f : ∀ j, momenta a j = eps k j z / l.val)
    {p : Mode (fine l M)} (hp : p ∈ fiber l q) (i : Axis) :
    u (line l q k (label l M p) z i) = u (momenta (p+a) i) := by
  rw [line,recover q p hp,← f]
  rw [show u (momenta p i + momenta a i) = u (momenta p i) * u (momenta a i) by
    simp [u,mul_add,Complex.exp_add],character,character,character]
  rfl
end
end YMCS.Torus.Schur.Window
