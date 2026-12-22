import DMFTFoundations

noncomputable section

namespace V0086Cert

open DMFTFoundations

theorem v0086_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec)
    (h_w : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hw : sumN N (fun j => w_vec j * Phi s j) =
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [h_w j hj]
  have hfac :
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) =
        inv_sN * sumN N (fun j => (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
    calc
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)
          = sumN N (fun j => inv_sN * ((sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)) := by
              apply sumN_ext
              intro j hj
              ring
      _ = inv_sN * sumN N (fun j => (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
              rw [sumN_scale_l]
  have hdist :
      sumN N (fun j => (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) =
        sumN N (fun j => sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j)) := by
    apply sumN_ext
    intro j hj
    exact (sumN_scale_r S_cnt (Phi s j) (fun u => c_w u * Phi u j)).symm
  have hcomm :
      sumN N (fun j => sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j)) =
        sumN S_cnt (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
    exact sumN_comm N S_cnt (fun j u => (c_w u * Phi u j) * Phi s j)
  have hinner :
      sumN S_cnt (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j)) =
        sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
    apply sumN_ext
    intro u hu
    calc
      sumN N (fun j => (c_w u * Phi u j) * Phi s j)
          = sumN N (fun j => (Phi s j * Phi u j) * c_w u) := by
              apply sumN_ext
              intro j hj
              ring
      _ = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
              rw [sumN_scale_r]
  have hpull :
      (inv_sN * inv_sN) * sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u) =
        sumN S_cnt (fun u => (inv_sN * inv_sN) * ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
    exact (sumN_scale_l S_cnt (inv_sN * inv_sN)
      (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)).symm
  have hgram :
      sumN S_cnt (fun u => (inv_sN * inv_sN) * ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) =
        sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    apply sumN_ext
    intro u hu
    unfold gram_from_Phi
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
            rw [hw]
    _ = inv_sN * (inv_sN * sumN N (fun j => (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j)) := by
            rw [hfac]
    _ = (inv_sN * inv_sN) * sumN N (fun j => (sumN S_cnt (fun u => c_w u * Phi u j)) * Phi s j) := by
            ring
    _ = (inv_sN * inv_sN) * sumN N (fun j => sumN S_cnt (fun u => (c_w u * Phi u j) * Phi s j)) := by
            rw [hdist]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => (c_w u * Phi u j) * Phi s j)) := by
            rw [hcomm]
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
            rw [hinner]
    _ = sumN S_cnt (fun u => (inv_sN * inv_sN) * ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
            rw [hpull]
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            rw [hgram]

end V0086Cert
