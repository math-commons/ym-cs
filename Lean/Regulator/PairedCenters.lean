import FrameRadius

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

variable {β τ : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
variable (B : Branch l M β τ A)

/-- The comparison includes all frames carrying one field in this
ball to another, independently of their distance from a constant. -/
def Matches {N : Shape} (F : Field N → ℝ) (s : ℝ) :=
  ∀ V : Field N, ∀ g, Small s V → Small s (rotate g V) → F (rotate g V) = F V

def Paired (s : ℝ) :=
  ∀ V : Field M, ∀ g, Small s V → Small s (rotate g V) →
    B.center (rotate g V) = rotate (expand l M g) (B.center V)

lemma undo {N : Shape} (g : Frames N) (V : Field N) :
    rotate g⁻¹ (rotate g V) = V := by
  funext i
  simp only [rotate,Pi.inv_apply,inv_inv]
  group

def Basin (s : ℝ) := ∀ V U, Small s V → Small s U → OnTree l M U →
  B.output V ≤ charge l M β τ A V U ∧ (charge l M β τ A V U ≤ B.output V → U = B.center V)

lemma trial {s q m : ℝ} (hq : 0 < q) (h : q ≤ s) (room : m + (q+q) ≤ s)
    (small : ∀ V, Small q V → OnTree l M (B.center V) ∧ Small m (B.center V))
    (basis : Basin B s) (old : Matches A s) {V : Field M} {g : Frames M}
    (a : Small q V) (b : Small q (rotate g V)) :
    B.output (rotate g V) ≤ B.output V ∧
      (B.output V ≤ B.output (rotate g V) →
        B.center (rotate g V) = rotate (expand l M g) (B.center V)) := by
  obtain ⟨ht,hu⟩ := small V a
  have k := small_mono (lifted_bound hq hq a b hu) room
  have w := basis _ _ (small_mono b h) k (rotate_tree ht g)
  have e := old _ _ (small_mono hu (by linarith : m ≤ s)) k
  have c : charge l M β τ A (rotate g V) (rotate (expand l M g) (B.center V)) =
      B.output V := by rw [charge, e, equal_distance]; rfl
  rw [c] at w
  exact ⟨w.1,fun t => (w.2 t).symm⟩

theorem pairing {s q m : ℝ} (hq : 0 < q) (h : q ≤ s) (room : m + (q+q) ≤ s)
    (small : ∀ V, Small q V → OnTree l M (B.center V) ∧ Small m (B.center V))
    (basis : Basin B s) (old : Matches A s) :
    Matches B.output q ∧ Paired B q := by
  have test := @trial l M β τ A B s q m hq h room small basis old
  have bound (V) (g) (a : Small q V) (b : Small q (rotate g V)) :
      B.output V ≤ B.output (rotate g V) := by
    have t := (test b (g := g⁻¹) (by rwa [undo])).1
    rwa [undo] at t
  exact ⟨fun V g a b => le_antisymm (test a b).1 (bound V g a b),
    fun V g a b => (test a b).2 (bound V g a b)⟩


theorem paired_near (old : ∃ s, 0 < s ∧ Matches A s)
    (r : Tower (fine l M) β C A) (o : Schur.Orbit τ (fine l M) β C)
    (ht : 0 < τ) (ha : Regular A) :
    ∃ q, 0 < q ∧ Matches B.output q ∧ Paired B q := by
  obtain ⟨t,tp,e⟩ := old
  obtain ⟨u,up,f⟩ := obtain_pair (strict_pair B r o ht ha)
  let s := min t u
  have sp : 0 < s := lt_min tp up
  have he : Matches A s := fun V g a b =>
    e V g (small_mono a (min_le_left _ _)) (small_mono b (min_le_left _ _))
  have hh : Basin B s := fun V U a b =>
    f V U (small_mono a (min_le_right _ _)) (small_mono b (min_le_right _ _))
  obtain ⟨v,vp,k⟩ := obtain_ball ((center_tree B).and
    ((center_tends B).eventually (near_small (half_pos sp))))
  let q := min v (s/4)
  have qp : 0 < q := by unfold q; positivity
  have hq : q ≤ s/4 := min_le_right _ _
  exact ⟨q,qp,pairing B qp (by linarith) (m := s/2) (by linarith)
    (fun V a => k V (small_mono a (min_le_left _ _))) hh he⟩

end
end YMCS.Torus.Vacuum.Slice
