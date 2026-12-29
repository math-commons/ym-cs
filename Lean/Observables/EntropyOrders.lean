import TimeContinuous

/-!
# Moving logarithmic derivatives of the priced partition function
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology Classical
namespace YMCS.Marked.Stress.Time
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
open Torus.Bridge.Chart Real
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {t x y z u v a b : ℝ} {n m j r : ℕ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}
variable {A C : ι → ℝ} {N M J K : ι → ℕ} {Q : ι → Mesh 1}
variable {F G X : ℕ → ℝ} {B D Y : ι → ℕ → ℝ}
variable {I : Type} [Fintype I] {W : ℕ → ℂ} {c : I → ℝ} {s : I → ℕ}

lemma from_limits (d : Smooth f)
    (v : ∀ r, movingLimit A l (diffs A B r) (signs f r)) : All A l B f := by
  intro r
  induction r generalizing B f with
  | zero => exact v 0
  | succ r ih =>
    refine ⟨v 0,d.diff,ih d.down (fun j => ?_)⟩
    rw [commute]
    have u : signs (negD f) j = signs f (j+1) := by
      induction j with
      | zero => rfl
      | succ j y => exact congrArg negD y
    rw [u]
    exact v _

def net (Q : ι → Mesh 1) (k : ℤ) (M J : ι → ℕ) (i : ι) (m : ℕ) :=
  panel (Q i) k m (M i) (J i)

theorem net_all (a : Regular P) (w : Replicas.Profile k P)
    (e : Tendsto (space Q) l (𝓝 0)) (p : 0 < x) (q : 0 < y)
    (b : tracks (space Q) l M x) (c : tracks (space Q) l J y) :
    All (space Q) l (net Q k M J) (fun t => rect P t x y) := by
  obtain ⟨X,h⟩ := a.trace.lists p q
  have v : Fine (space Q) l := ⟨fun i => (Q i).pos,e⟩
  have z := panel_limit (Q:=Q) (M:=M) (J:=J) w e p q b c
  apply from_limits (heat_smooth h)
  intro r
  match r with
  | 0 => exact z
  | 1 =>
    intro t u N d
    refine (layer_limit (Q:=Q) w a e u p q d b c).neg.congr fun i => ?_
    simp only [net,diffs,delta,layer,down,space,← neg_div,neg_sub]
  | j+2 =>
    rw [signs_eq]
    exact higher v (heat_smooth h) z (fun i => step_valid (Q i) k (M i) (J i)) (by omega)

lemma lengths_all (p : Fine A l) : All A l (fun i n => A i * n) (fun t => t) := by
  intro r
  have e : movingLimit A l (fun i n => A i * n) (fun t => t) := fun _ _ _ u => u
  cases r with
  | zero => exact e
  | succ r =>
    refine ⟨e,fun _ _ => differentiableAt_id,?_⟩
    refine (constant (l:=l) (tendsto_const_nhds (x:=(-1:ℝ))) A r).replace ?_ ?_
    · intro i m
      simp only [delta,down,Nat.cast_add,Nat.cast_one]
      have h := p.1 i
      field_simp
      ring
    intro t _
    simp [negD]

#print axioms from_limits
#print axioms net_all
#print axioms lengths_all

end YMCS.Marked.Stress.Time
