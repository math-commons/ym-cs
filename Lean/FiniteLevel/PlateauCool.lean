import PlateauSides
/-!
# Squaring the entire discarded trace after a doubling of time
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
def twice (F : Box) : Box := fun t x y => F (2*t) (2*x) (2*y)

lemma heat_twice (w : HeatList f X) :
    HeatList (fun t => f (2*t)) (fun j => X j ^ 2) := by
  refine ⟨fun j => sq_nonneg _,fun i j v => pow_le_pow_left₀ (w.1 _) (w.2.1 v) _,?_⟩
  intro s u
  have y := w.2.2 (2*s) (by positivity)
  simpa only [fun i => Real.rpow_mul (w.1 i) 2 s,Real.rpow_two] using y

lemma trace_twice (w : Trace F) : Trace (twice F) := by
  constructor
  · intro t x y p q r
    exact w.turn (by positivity : 0 < 2*t) (by positivity : 0 < 2*x) (by positivity : 0 < 2*y)
  intro x y p q
  obtain ⟨X,h⟩ := w.lists (by positivity : 0 < 2*x) (by positivity : 0 < 2*y)
  exact ⟨_,heat_twice h⟩

theorem Tail.square (b : Tail X ε) (a : Flat f d B δ) (w : HeatList f X)
    (l : 3 ≤ B) (c : δ ≤ 1/128) (e : 0 ≤ ε) : Tail (fun j => X j ^ 2) (ε^2) := by
  have h (i : ℕ) : small (X i ^ 2) ≤ ε * small (X i) := by
    rw [a.square_small w l c i,sq]
    exact mul_le_mul_of_nonneg_right (b.single w.1 _) (small_nn (w.1 _))
  obtain ⟨s,y,j⟩ := b
  have u := (summable_small (heat_twice w)).hasSum
  exact ⟨_,u,(hasSum_le h u (y.mul_left ε)).trans (by rw [sq];gcongr)⟩

lemma Band.longer (a : Band f d B δ K) (l : 3 ≤ B)
    (e : 0 ≤ δ) (c : δ ≤ 1/128) : Band f d (2*B) (128*δ) K := by
  obtain ⟨X,w,b⟩ := a.heat
  exact ⟨a.flat.twice w l c,X,w,b.mono (pow_le_pow_left₀ e (by linarith) _)⟩

theorem Band.cool (a : Band f d B δ K) (l : 3 ≤ B)
    (e : 0 ≤ δ) (c : δ ≤ 1/128) : Band (fun t => f (2*t)) d B (128*δ) (2*K) := by
  obtain ⟨X,w,b⟩ := a.heat
  refine ⟨?_,_,heat_twice w,(b.square a.flat w l c (by positivity)).mono ?_⟩
  · rintro t ⟨u,v⟩
    exact a.flat.twice w l c (2*t) ⟨by linarith,by linarith⟩
  rw [← pow_mul,mul_comm K 2]
  exact pow_le_pow_left₀ e (by linarith) _

#print axioms heat_twice
#print axioms trace_twice
#print axioms Tail.square
#print axioms Band.longer
#print axioms Band.cool
end YMCS.Marked.FiniteLevel.Plateau
