import TransportChoice
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

variable {k : Axis} (U : Field (fine l M))

def layer (l : ℕ+) (M : Shape) (i : Axis) := keep (phase l M i)

lemma layer_cut (l : ℕ+) (M : Shape) (i : Axis) : Cut (layer l M i) :=
  screen_cut (fun x => phase l M i x = 0)

lemma layer_cycle (i : Axis) : Cycle (layer l M i) (kernel U i) l.val := by
  refine hop_cycle U i ?_
  intro a b w
  have g : step a.1 i = b.1 := by
    by_contra h
    exact w (by simp [flight,shift,h])
  rw [← g,phase_step]

lemma layer_side (e : i ≠ j) : Commute (layer l M i) (kernel U j) := by
  apply screen_commute
  intro a b w
  have g : step a.1 j = b.1 ∨ step b.1 j = a.1 := by
    by_contra! h
    exact w (by simp [kernel,hop,shift,h])
  rcases g with g|g
  · rw [← g,phase_side _ e]
  · rw [← g,phase_side _ e]

lemma transverse (a : i ≠ j) (b : i ≠ k) (r t : ℕ) :
    Commute (layer l M i) (1-kernel U j^r-kernel U k^t) :=
  ((Commute.one_right _).sub_right ((layer_side U a).pow_right r)).sub_right
    ((layer_side U b).pow_right t)

lemma layer_interval (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (r t : ℕ)
    {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1) (x : Vec (fine l M)) :
    let F := interp (layer l M i) (stride (fine l M) i 1)
      (1-stride (fine l M) j r-stride (fine l M) k t) u
    ‖x‖ ≤ 4*(l.val:ℝ)*‖act F x‖ ∧ ‖act F x‖ ≤ 5*‖x‖ := by
  refine ⟨stride_lower (layer_cut _ _ _) a b c r t ?_ (transverse 1 a b r t) v x,
    stride_upper (layer_cut _ _ _) i j k r t v x⟩
  rw [stride,pow_one]
  exact layer_cycle 1 i
end
end YMCS.Torus.WilsonFree.Layers
