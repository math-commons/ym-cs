import LayerInterpolation
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

variable (p : Cut P) (s : star S*S = 1)
variable (e : Cycle P S m)


include p s e in
lemma interpolated_lower (a : Commute P A)
    (g : ∀ x : Vec N, ‖x‖ ≤ ‖act (1-S^m+A) x‖)
    (f : ∀ x : Vec N, ‖act A x‖ ≤ ‖act (1-S+A) x‖)
    {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1) (x : Vec N) :
    ‖x‖ ≤ 4*(m:ℝ)*‖act (interp P S A u) x‖ :=
  WilsonPath.flat (by positivity) (open_lower p s e a g x) (compare p f v x)

include p in
lemma stride_lower {i j k : Axis} (a : i ≠ j) (b : i ≠ k) (c : j ≠ k)
    (r t : ℕ) (e : Cycle P (stride N i 1) m)
    (w : Commute P (1-stride N j r-stride N k t))
    {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1) (x : Vec N) :
    ‖x‖ ≤ 4*(m:ℝ)*‖act (interp P (stride N i 1) (1-stride N j r-stride N k t) u) x‖ := by
  refine interpolated_lower p (stride_unit _ _ _) e w ?_
    (full_lower (stride_unit _ _ _) (stride_unit _ _ _) (stride_unit _ _ _)
      (stride_pair _ a _ _) (stride_pair _ b _ _)) v x
  intro y
  rw [show stride N i 1 ^ m = stride N i m by rw [stride,pow_one,stride]]
  exact (transverse_lower (stride_unit _ _ _) (stride_unit _ _ _) (stride_pair _ c _ _) y).trans
    (full_lower (stride_unit _ _ _) (stride_unit _ _ _) (stride_unit _ _ _)
      (stride_pair _ a _ _) (stride_pair _ b _ _) y)

include p in
lemma stride_upper (i j k : Axis) (r t : ℕ) {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1)
    (x : Vec N) :
    ‖act (interp P (stride N i 1) (1-stride N j r-stride N k t) u) x‖ ≤ 5*‖x‖ := by
  rw [alternate,run_add,run_mul]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (p.convex v _)).trans ?_)
  rw [run_sub,run_one,run_sub,run_sub,run_one]
  refine (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans ?_
  rw [run_isometry (stride_unit _ _ _),run_isometry (stride_unit _ _ _)]
  have w := norm_sub_le x (act (stride N j r) x)
  rw [run_isometry (stride_unit _ _ _)] at w
  linarith
end
end YMCS.Torus.WilsonFree.Layers
