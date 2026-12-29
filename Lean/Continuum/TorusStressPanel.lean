import TorusStressSecant
/-! Keep exactly the old subtraction while varying the three physical side counts. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}


open Torus.Bridge.Chart Torus.Vacuum.Forest

def offset (q : Mesh 1) (k : ℤ) :=
  Real.log (Z (cube q.ref) (beta 1 q.a) k).re / count (cube q.ref)

def panel (q : Mesh 1) (k : ℤ) (n m j : ℕ) :=
  normalized (beta 1 q.a) k (offset q k) (dim n m j)

lemma panel_axis (q : Mesh 1) (k : ℤ) (m j : ℕ) :
    AxisTrace (fun n => panel q k n m j) := by
  simpa only [mul_one,panel] using wilson (Stencil.beta_pos q).le k (offset q k) m j one_pos

lemma anchor (q : Mesh 1) (k : ℤ) :
    normalized (beta 1 q.a) k (offset q k) q.sides = balance q k 1 := by
  have d : count (cube q.ref) ≠ 0 := (one_pos.trans_le (count_ge _)).ne'
  have w : count q.sides = volumeRatio q * count (cube q.ref) := (cube_vol q).symm
  rw [ShortTrace.normalized,w,balance,offset,mul_one,mul_assoc,mul_div_cancel₀ _ d]

def submesh (q : Mesh 1) (n m j : ℕ) (a : 2 ≤ n) (b : 2 ≤ m) (c : 2 ≤ j) : Mesh 1 :=
  ⟨q.a,q.pos,dim n m j,by
    intro i
    fin_cases i
    · exact b.trans (le_max_right _ _)
    · exact c.trans (le_max_right _ _)
    exact a.trans (le_max_right _ _),q.ref,q.ref_count,q.nearest⟩

lemma panel_eq (q : Mesh 1) (k : ℤ) {n m j : ℕ} (a : 2 ≤ n) (b : 2 ≤ m) (c : 2 ≤ j) :
    panel q k n m j = balance (submesh q n m j a b c) k 1 :=
  anchor (submesh q n m j a b c) k

end YMCS.Marked.Stress
end
