import TorusStressLayer
/-! Scale derivatives on an arbitrary box, evaluated with one step per axis. -/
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

def ticks3 (q : Mesh 1) (k : ℤ) (S : Shape) :=
  let a := q.a
  let n := (S 2).val
  let m := (S 0).val
  let j := (S 1).val
  (-(a*n)) * layer q k n m j + -(a*m) * layer q k m j n + -(a*j) * layer q k j n m

def lengthsOf (q : Mesh 1) (S : Shape) : Period := fun i => q.a * (S i).val

lemma ticks3_limit (f : Replicas.Profile k P) (w : Regular P)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : L ∈ sizes)
    {S : ι → Shape} (e : Tendsto (fun i => lengthsOf (Q i) (S i)) l (𝓝 L)) :
    Tendsto (fun i => ticks3 (Q i) k (S i)) l (𝓝 (radial P L 1)) := by
  have a (j : Axis) : tracks (fun i => (Q i).a) l (fun i => (S i j).val) (L j) :=
    tendsto_pi_nhds.mp e j
  have g (j : Axis) : Tendsto (fun i => (Q i).a * (S i j).val) l (𝓝 (L j)) := a j
  have v (u v b : Axis) := (g u).neg.mul (layer_limit (Q:=Q) f w d (p u) (p v) (p b)
    (a u) (a v) (a b))
  simp only [radial,one_pow,div_one]
  exact ((v 2 0 1).add (v 0 1 2)).add (v 1 2 0)

end YMCS.Marked.Stress
end
