import TorusStressStrip
/-! Three directional accepted responses at a common base rectangle. -/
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

open Torus.Vacuum.Forest (count)

def sumRead (q : Mesh 1) (k : ℤ) (R : Selection) (w : ℕ) (S : Shape) :=
  let n := (S 2).val
  let m := (S 0).val
  let j := (S 1).val
  reading q k R w n m j + reading q k R w m j n + reading q k R w j n m

lemma sum_limit (f : Replicas.Profile k P) (h : Regular P) (g : Reliable k R)
    (d : Tendsto (fun i => (Q i).a) l (𝓝 0)) (p : L ∈ sizes)
    {S : ι → Shape} (e : Tendsto (fun i => lengthsOf (Q i) (S i)) l (𝓝 L))
    (b : tracks (fun i => (Q i).a) l W 0) (v : ∀ᶠ i in l, 0 < W i) :
    Tendsto (fun i => sumRead (Q i) k R (W i) (S i) + 3*count (S i)*offset (Q i) k)
      l (𝓝 (radial P L 1)) := by
  have a (j : Axis) : tracks (fun i => (Q i).a) l (fun i => (S i j).val) (L j) :=
    tendsto_pi_nhds.mp e j
  have u (x y z : Axis) := strip_limit (Q:=Q) f h g d (p x) (p y) (p z)
    (a x) (a y) (a z) b v
  simp only [radial,one_pow,div_one]
  refine (((u 2 0 1).add (u 0 1 2)).add (u 1 2 0)).congr fun i => ?_
  simp only [sumRead,compensated,count_three]
  ring

end YMCS.Marked.Stress
end
