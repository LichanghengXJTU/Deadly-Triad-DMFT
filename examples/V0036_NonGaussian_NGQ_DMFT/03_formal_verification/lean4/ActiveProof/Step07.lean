import DMFTFoundations

noncomputable section

namespace V0036Cert

open DMFTFoundations

theorem v0036_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (h_w : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hstep1 :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w j]
  have hstep2 :
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) =
        inv_sN * sumN N (fun j =>
          (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    have hcongr :
        sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) =
        sumN N (fun j =>
          inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
      apply sumN_ext
      intro j hj
      ring
    rw [hcongr]
    exact sumN_scale_l N inv_sN (fun j =>
      (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
  have hswap :
      sumN N (fun j =>
          (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) =
        sumN S_cnt (fun u =>
          (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    have h1 :
        sumN N (fun j =>
          (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) =
          sumN N (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
      apply sumN_ext
      intro j hj
      rw [sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
    have h2 :
        sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) =
          sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
      exact sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)
    have h3 :
        sumN S_cnt (fun u =>
          sumN N (fun j => (Phi u j * c_w u) * Phi s j)) =
          sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
      apply sumN_ext
      intro u hu
      have h3inner :
          sumN N (fun j => (Phi u j * c_w u) * Phi s j) =
            sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
        apply sumN_ext
        intro j hj
        ring
      rw [h3inner]
      exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)
    rw [h1, h2, h3]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          rw [hstep1]
    _ = inv_sN * (inv_sN * sumN N (fun j =>
          (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
          rw [hstep2]
    _ = inv_sN * (inv_sN * sumN S_cnt (fun u =>
          (sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
          rw [hswap]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
          (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
          ring
    _ = sumN S_cnt (fun u =>
          (inv_sN * inv_sN) *
            ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
          rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)]
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          unfold gram_from_Phi
          ring

end V0036Cert
