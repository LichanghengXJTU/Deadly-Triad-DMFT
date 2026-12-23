import DMFTFoundations

noncomputable section

namespace V0187Cert

open DMFTFoundations

theorem v0187_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (h_expand : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  let F : ℕ → ℕ → ℝ := fun j u => (Phi s j * Phi u j) * c_w u

  have hinner : ∀ j, j < N →
      w_vec j * Phi s j = inv_sN * sumN S_cnt (fun u => F j u) := by
    intro j hj
    rw [h_expand j hj]
    have h1 :
        sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j
          = sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j) := by
      exact (sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)).symm
    have h2 :
        sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)
          = sumN S_cnt (fun u => F j u) := by
      apply sumN_ext
      intro u hu
      dsimp [F]
      ring
    calc
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
          = inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
              ring
      _ = inv_sN * sumN S_cnt (fun u => F j u) := by
              rw [h1, h2]

  have hL :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) *
            sumN N (fun j => sumN S_cnt (fun u => F j u)) := by
    have hs :
        sumN N (fun j => w_vec j * Phi s j)
          = sumN N (fun j => inv_sN * sumN S_cnt (fun u => F j u)) := by
      apply sumN_ext
      intro j hj
      exact hinner j hj
    calc
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
          = inv_sN *
              sumN N (fun j => inv_sN * sumN S_cnt (fun u => F j u)) := by
                rw [hs]
      _ = inv_sN *
              (inv_sN * sumN N (fun j => sumN S_cnt (fun u => F j u))) := by
                rw [sumN_scale_l N inv_sN
                  (fun j => sumN S_cnt (fun u => F j u))]
      _ = (inv_sN * inv_sN) *
              sumN N (fun j => sumN S_cnt (fun u => F j u)) := by
                ring

  have hComm :
      sumN N (fun j => sumN S_cnt (fun u => F j u))
        = sumN S_cnt (fun u => sumN N (fun j => F j u)) := by
    exact sumN_comm N S_cnt F

  have hR :
      sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = (inv_sN * inv_sN) *
            sumN S_cnt (fun u => sumN N (fun j => F j u)) := by
    have hpoint : ∀ u,
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u
          = (inv_sN * inv_sN) * sumN N (fun j => F j u) := by
      intro u
      unfold gram_from_Phi
      have hscale :
          sumN N (fun j => (Phi s j * Phi u j) * c_w u)
            = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
        exact sumN_scale_r N (c_w u)
          (fun j => Phi s j * Phi u j)
      dsimp [F]
      rw [hscale]
      ring
    have hsum :
        sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt (fun u =>
              (inv_sN * inv_sN) * sumN N (fun j => F j u)) := by
      apply sumN_ext
      intro u hu
      exact hpoint u
    calc
      sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
          = sumN S_cnt (fun u =>
              (inv_sN * inv_sN) * sumN N (fun j => F j u)) := hsum
      _ = (inv_sN * inv_sN) *
            sumN S_cnt (fun u => sumN N (fun j => F j u)) := by
              rw [sumN_scale_l S_cnt (inv_sN * inv_sN)
                (fun u => sumN N (fun j => F j u))]

  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) *
            sumN N (fun j => sumN S_cnt (fun u => F j u)) := hL
    _ = (inv_sN * inv_sN) *
            sumN S_cnt (fun u => sumN N (fun j => F j u)) := by
              rw [hComm]
    _ = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := hR.symm

end V0187Cert

end
