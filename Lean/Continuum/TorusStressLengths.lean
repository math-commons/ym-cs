import TorusStressIncreasing
/-! Moving integer counts approximate all physical periods, with no imposed rate. -/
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

variable {F : ℕ → ℝ} {n m j : ℕ}

variable {A : ι → ℝ} {N M : ι → ℕ} {B : ι → ℕ → ℝ}

def tracks (A : ι → ℝ) (l : Filter ι) (N : ι → ℕ) (t : ℝ) :=
  Tendsto (fun i => A i * N i) l (𝓝 t)

lemma ordered (h : ∀ i, 0 < A i) (b : tracks A l N t) (d : tracks A l M u) (p : t < u) :
    ∀ᶠ i in l, N i < M i := by
  filter_upwards [Tendsto.eventually_lt b d p] with i v
  exact_mod_cast (lt_of_mul_lt_mul_left v (h i).le)

lemma many (a : Tendsto A l (𝓝 0)) (b : tracks A l N t) (p : 0 < t) (m : ℕ) :
    ∀ᶠ i in l, m ≤ N i := by
  have e := a.mul_const (m:ℝ)
  rw [zero_mul] at e
  filter_upwards [Tendsto.eventually_lt e b p,(show Tendsto (fun i => A i * N i) l _ from b).eventually (lt_mem_nhds p)]
    with i g f
  have z : 0 < A i := pos_of_mul_pos_left f (by positivity : 0 ≤ (N i:ℝ))
  exact (show m < N i by exact_mod_cast (lt_of_mul_lt_mul_left g z.le)).le

def ticks (A : ι → ℝ) (t : ℝ) := fun i => (roundSize t (A i)).val

lemma ticks_limit (v : ∀ i, 0 < A i) (a : Tendsto A l (𝓝 0)) (p : 0 < t) :
    tracks A l (ticks A t) t := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x:=t))
    (show Tendsto (fun i => t+A i) l (𝓝 t) by simpa using a.const_add t)
  · exact fun i => (rounded p (v i)).1
  exact fun i => (rounded p (v i)).2

end YMCS.Marked.Stress
end
