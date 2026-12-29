import TorusStressWidth
/-! Uncompensated accepted logarithms and a volume term independent of the strip width. -/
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

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
variable {W : ι → ℕ} {w : ℕ}

def reading (q : Mesh 1) (k : ℤ) (R : Selection) (w n m j : ℕ) :=
  -((n:ℝ)/w) * (massLog q k R (n+w) m j - massLog q k R n m j)

def compensated (q : Mesh 1) (k : ℤ) (R : Selection) (w n m j : ℕ) :=
  reading q k R w n m j + n*(m:ℝ)*j*offset q k

lemma compensation (q : Mesh 1) (k : ℤ) (R : Selection) (h : 0 < w) (n m j : ℕ) :
    -(q.a*n) * corrected q k R n (n+w) m j = compensated q k R w n m j := by
  unfold corrected measured compensated reading
  rw [Nat.cast_add,show q.a*((n:ℝ)+w)-q.a*n = q.a*w by ring]
  have p := q.pos
  field_simp
  ring

theorem strip_limit (f : Replicas.Profile k P) (h : Regular P) (g : Reliable k R)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (a : tracks (fun i => (Q i).a) l N t)
    (b : tracks (fun i => (Q i).a) l M x)
    (c : tracks (fun i => (Q i).a) l J y)
    (e : tracks (fun i => (Q i).a) l W 0) (v : ∀ᶠ i in l, 0 < W i) :
    Tendsto (fun i => compensated (Q i) k R (W i) (N i) (M i) (J i)) l
      (𝓝 (-t * force (rect P) t x y)) := by
  have z : Tendsto (fun i => (Q i).a * N i) l (𝓝 t) := a
  have u : tracks (fun i => (Q i).a) l (fun i => N i + W i) t := by
    have g₀ := z.add e
    rw [add_zero] at g₀
    exact g₀.congr fun i => by rw [Nat.cast_add,mul_add]
  have b₀ := width_limit (Q:=Q) f h g d p r s a u b c
    (v.mono fun _ i => Nat.lt_add_of_pos_right i)
  exact (z.neg.mul b₀).congr' (v.mono fun i j => compensation _ _ _ j _ _ _)

end YMCS.Marked.Stress
end
