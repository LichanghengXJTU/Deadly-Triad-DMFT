import DMFTFoundations

noncomputable section

namespace V0123Cert

open DMFTFoundations

theorem v0123_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (s : ℕ)
    (w_vec : Vec) (Phi : Mat) (c_w : Vec)
    (h_w : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h_sub :
      sumN N (fun j => w_vec j * Phi s j) =
        sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
    apply sumN_ext
    intro j _
    rw [h_w j]
  have h_scale :
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) =
        inv_sN * sumN N (fun j =>
          (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
    calc
      sumN N (fun j =>
          (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)
          = sumN N (fun j =>
              inv_sN * ((sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)) := by
            apply sumN_ext
            intro j _
            ring
      _ = inv_sN * sumN N (fun j =>
              (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
            rw [sumN_scale_l]
  have h_inner_swap :
      sumN N (fun j =>
          (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) =
        sumN N (fun j =>
          sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j)) := by
    apply sumN_ext
    intro j _
    exact (sumN_scale_r S_cnt (Phi s j) (fun u => c_w u * Phi u j)).symm
  have h_swap :
      sumN N (fun j =>
          sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j)) =
        sumN S_cnt (fun u =>
          sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (c_w u * Phi u j) * Phi s j)
  have h_factor : ∀ u,
      sumN N (fun j => (c_w u * Phi u j) * Phi s j) =
        c_w u * sumN N (fun j => Phi s j * Phi u j) := by
    intro u
    calc
      sumN N (fun j => (c_w u * Phi u j) * Phi s j)
          = sumN N (fun j => c_w u * (Phi u j * Phi s j)) := by
            apply sumN_ext
            intro j _
            ring
      _ = c_w u * sumN N (fun j => Phi u j * Phi s j) := by
            rw [sumN_scale_l]
      _ = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
            congr 1
            apply sumN_ext
            intro j _
            ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
          rw [h_sub]
    _ = inv_sN * (inv_sN * sumN N (fun j =>
            (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)) := by
          rw [h_scale]
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
          ring
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
          rw [h_inner_swap, h_swap]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
          congr 1
          apply sumN_ext
          intro u _
          exact h_factor u
    _ = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j))]
          apply sumN_ext
          intro u _
          unfold gram_from_Phi
          ring

end V0123Cert
