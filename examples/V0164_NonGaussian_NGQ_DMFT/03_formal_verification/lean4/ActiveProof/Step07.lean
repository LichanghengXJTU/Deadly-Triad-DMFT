import DMFTFoundations

noncomputable section

namespace V0164Cert

open DMFTFoundations

theorem v0164_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ)
    (Phi : Mat) (c_w w_vec : Vec)
    (hw : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hsub :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j =>
            inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
    ring
  have hscale :
      sumN N (fun j =>
          inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j))
        = inv_sN * sumN N (fun j =>
            sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
    exact sumN_scale_l N inv_sN
      (fun j => sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
  have hinner1 :
      sumN N (fun j =>
          sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
        = sumN N (fun j =>
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j)
      (fun u => Phi u j * c_w u)).symm
  have hcomm :
      sumN N (fun j =>
          sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N S_cnt
      (fun j u => (Phi u j * c_w u) * Phi s j)
  have hinner2 :
      sumN S_cnt (fun u =>
          sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    apply sumN_ext
    intro u hu
    have hpt :
        sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
      apply sumN_ext
      intro j hj
      ring
    rw [hpt]
    exact sumN_scale_r N (c_w u)
      (fun j => Phi s j * Phi u j)
  have hcore :
      sumN N (fun j =>
          sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
        = sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    calc
      sumN N (fun j =>
          sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)
          = sumN N (fun j =>
              sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := hinner1
      _ = sumN S_cnt (fun u =>
            sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := hcomm
      _ = sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := hinner2
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
          rw [hsub]
    _ = inv_sN * (inv_sN * sumN N (fun j =>
            sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
          rw [hscale]
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
          ring
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
          rw [hcore]
    _ = sumN S_cnt (fun u =>
          gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          rw [← sumN_scale_l]
          apply sumN_ext
          intro u hu
          unfold gram_from_Phi
          ring

end V0164Cert
