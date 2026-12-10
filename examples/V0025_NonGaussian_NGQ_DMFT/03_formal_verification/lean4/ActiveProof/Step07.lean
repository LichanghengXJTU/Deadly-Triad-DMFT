import DMFTFoundations

noncomputable section

namespace V0025Cert

open DMFTFoundations

def step07_kernelAction (N : ℕ) (K : Mat) (c : Vec) : Vec :=
  fun i => sumN N (fun j => K i j * c j)

def step07_quad (N : ℕ) (K : Mat) (c : Vec) : ℝ :=
  (1 / 2 : ℝ) * dot N c (step07_kernelAction N K c)

def step07_bilin (N : ℕ) (K : Mat) (x y : Vec) : ℝ :=
  sumN N (fun i => sumN N (fun j => x i * K i j * y j))

theorem v0025_ngq_step07_kernel_span_projection
    (N : ℕ) (K : Mat) (c v : Vec)
    (hK : ∀ i j : ℕ, K i j = K j i) :
    step07_quad N K (fun i => c i + v i)
      = step07_quad N K c + dot N (step07_kernelAction N K c) v + step07_quad N K v := by
  have hBadd_l : ∀ x y z : Vec,
      step07_bilin N K (fun i => x i + y i) z =
        step07_bilin N K x z + step07_bilin N K y z := by
    intro x y z
    unfold step07_bilin
    rw [← sumN_plus]
    apply sumN_ext
    intro i hi
    rw [← sumN_plus]
    apply sumN_ext
    intro j hj
    ring
  have hBadd_r : ∀ x y z : Vec,
      step07_bilin N K x (fun i => y i + z i) =
        step07_bilin N K x y + step07_bilin N K x z := by
    intro x y z
    unfold step07_bilin
    rw [← sumN_plus]
    apply sumN_ext
    intro i hi
    rw [← sumN_plus]
    apply sumN_ext
    intro j hj
    ring
  have hExpand :
      step07_bilin N K (fun i => c i + v i) (fun i => c i + v i)
        = step07_bilin N K c c + step07_bilin N K c v
          + step07_bilin N K v c + step07_bilin N K v v := by
    calc
      step07_bilin N K (fun i => c i + v i) (fun i => c i + v i)
          = step07_bilin N K c (fun i => c i + v i)
              + step07_bilin N K v (fun i => c i + v i) := by
                exact hBadd_l c v (fun i => c i + v i)
      _ = (step07_bilin N K c c + step07_bilin N K c v)
              + (step07_bilin N K v c + step07_bilin N K v v) := by
                rw [hBadd_r c c v, hBadd_r v c v]
      _ = step07_bilin N K c c + step07_bilin N K c v
              + step07_bilin N K v c + step07_bilin N K v v := by
                ring
  have hSym : step07_bilin N K c v = step07_bilin N K v c := by
    unfold step07_bilin
    rw [sumN_comm N N (fun i j => v i * K i j * c j)]
    apply sumN_ext
    intro a ha
    apply sumN_ext
    intro b hb
    rw [hK a b]
    ring
  have hGrad : dot N (step07_kernelAction N K c) v = step07_bilin N K c v := by
    have hExpandDot :
        dot N (step07_kernelAction N K c) v
          = sumN N (fun i => sumN N (fun j => K i j * c j * v i)) := by
      unfold dot
      apply sumN_ext
      intro i hi
      unfold step07_kernelAction
      exact (sumN_scale_r N (v i) (fun j => K i j * c j)).symm
    calc
      dot N (step07_kernelAction N K c) v
          = sumN N (fun i => sumN N (fun j => K i j * c j * v i)) := hExpandDot
      _ = sumN N (fun j => sumN N (fun i => K i j * c j * v i)) := by
            rw [sumN_comm N N (fun i j => K i j * c j * v i)]
      _ = sumN N (fun i => sumN N (fun j => c i * K i j * v j)) := by
            apply sumN_ext
            intro a ha
            apply sumN_ext
            intro b hb
            rw [hK b a]
            ring
      _ = step07_bilin N K c v := by
            unfold step07_bilin
            rfl
  have hQ : ∀ x : Vec, step07_quad N K x = (1 / 2 : ℝ) * step07_bilin N K x x := by
    intro x
    have hdot :
        dot N x (step07_kernelAction N K x)
          = sumN N (fun i => sumN N (fun j => x i * K i j * x j)) := by
      unfold dot
      apply sumN_ext
      intro i hi
      unfold step07_kernelAction
      rw [← sumN_scale_l N (x i) (fun j => K i j * x j)]
      apply sumN_ext
      intro j hj
      ring
    unfold step07_quad step07_bilin
    exact congrArg (fun t : ℝ => (1 / 2 : ℝ) * t) hdot
  have hQc := hQ c
  have hQv := hQ v
  have hQcv := hQ (fun i => c i + v i)
  calc
    step07_quad N K (fun i => c i + v i)
        = (1 / 2 : ℝ) * step07_bilin N K (fun i => c i + v i) (fun i => c i + v i) := hQcv
    _ = (1 / 2 : ℝ) * (step07_bilin N K c c + step07_bilin N K c v
          + step07_bilin N K v c + step07_bilin N K v v) := by
            rw [hExpand]
    _ = (1 / 2 : ℝ) * step07_bilin N K c c
          + step07_bilin N K c v
          + (1 / 2 : ℝ) * step07_bilin N K v v := by
            rw [← hSym]
            ring
    _ = step07_quad N K c + dot N (step07_kernelAction N K c) v + step07_quad N K v := by
            rw [hQc, hQv, hGrad]

end V0025Cert
