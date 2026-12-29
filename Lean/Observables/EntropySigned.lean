import EntropyOrders

/-!
# All time derivatives of the adjacent signed entropy estimator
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

def entropy (f : ℝ → ℝ) (t : ℝ) := f t - t * deriv f t

def adjacent (F : ℕ → ℝ) (m : ℕ) := F m - m * (F (m+1) - F m)

lemma adjacent_all (h : All A l B f) (p : Fine A l) :
    All A l (fun i => adjacent (B i)) (entropy f) := by
  intro r
  refine ((h r).add (((lengths_all p) r).mul (h.drop r) p)).replace ?_ ?_
  · intro i m
    simp only [delta,down,adjacent]
    have y := p.1 i
    field_simp
    ring
  intro t _
  simp [entropy,negD,sub_eq_add_neg]

lemma adjacent_adjust (Q : ι → Mesh 1) (k : ℤ) (M J : ι → ℕ) (i : ι)
    (p : 1 ≤ M i) (h : 1 ≤ J i) (m : ℕ) (v : 2 ≤ m) :
    adjacent (net Q k M J i) m = adjacent (bare Q k M J i) m := by
  unfold adjacent net
  rw [price Q k M J i p h _ v,price Q k M J i p h _ (by omega)]
  simp only [adjust,Nat.cast_add,Nat.cast_one]
  ring

lemma step_tail (a : ℝ) (g : ∀ m, 2 ≤ m → F m = G m)
    (j m : ℕ) (p : 2 ≤ m) : step a F j m = step a G j m := by
  induction j generalizing m with
  | zero => exact g m p
  | succ j ih =>
    simp only [step,down,ih m p,ih (m+1) (by omega)]

theorem entropy_signed (a : Regular P) (w : Replicas.Profile k P)
    (e : Tendsto (space Q) l (𝓝 0)) (p : 0 < x) (q : 0 < y)
    (b : tracks (space Q) l M x) (c : tracks (space Q) l J y) (r : ℕ) :
    movingLimit (space Q) l (fun i => step (space Q i) (adjacent (bare Q k M J i)) r)
      (fun t => (-1:ℝ)^r * iteratedDeriv r (entropy (fun s => rect P s x y)) t) := by
  have u := adjacent_all (net_all a w e p q b c) ⟨fun i => (Q i).pos,e⟩
  intro t g N h
  refine (u.read r t g N h).congr' ?_
  filter_upwards [many e b p 1,many e c q 1,many e h g 2] with i u v z
  exact step_tail _ (adjacent_adjust Q k M J i u v) r _ z

#print axioms adjacent_all
#print axioms adjacent_adjust
#print axioms step_tail
#print axioms entropy_signed

end YMCS.Marked.Stress.Time
