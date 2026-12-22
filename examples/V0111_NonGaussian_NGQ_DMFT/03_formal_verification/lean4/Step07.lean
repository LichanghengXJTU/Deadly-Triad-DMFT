import DMFTFoundations

noncomputable section

namespace V0111Cert

open DMFTFoundations

theorem v0111_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w w_vec : Vec) (s : ℕ)
    (hw : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 : sumN N (fun j => w_vec j * Phi s j)
      = sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply sumN_ext
    intro j hj
    rw [hw j hj]
  have h2 : sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
      = inv_sN * sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
    calc
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = sumN N (fun j => inv_sN * (Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))) := by
              apply sumN_ext
              intro j hj
              ring
      _ = inv_sN * sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
              exact sumN_scale_l N inv_sN (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
  have h3 : sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
      = sumN S_cnt (fun u => sumN N (fun j => Phi s j * (Phi u j * c_w u))) := by
    have h_inner : sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
        = sumN N (fun j => sumN S_cnt (fun u => Phi s j * (Phi u j * c_w u))) := by
      apply sumN_ext
      intro j hj
      exact (sumN_scale_l S_cnt (Phi s j) (fun u => Phi u j * c_w u)).symm
    rw [h_inner]
    exact sumN_comm N S_cnt (fun j u => Phi s j * (Phi u j * c_w u))
  have h4 : (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    rw [h3]
    have h_out : (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => Phi s j * (Phi u j * c_w u)))
        = sumN S_cnt (fun u => (inv_sN * inv_sN) * sumN N (fun j => Phi s j * (Phi u j * c_w u))) := by
      exact (sumN_scale_l S_cnt (inv_sN * inv_sN)
        (fun u => sumN N (fun j => Phi s j * (Phi u j * c_w u)))).symm
    rw [h_out]
    apply sumN_ext
    intro u hu
    have h_scale_symm : (inv_sN * inv_sN) * sumN N (fun j => Phi s j * (Phi u j * c_w u))
        = sumN N (fun j => (inv_sN * inv_sN) * (Phi s j * (Phi u j * c_w u))) := by
      exact (sumN_scale_l N (inv_sN * inv_sN)
        (fun j => Phi s j * (Phi u j * c_w u))).symm
    rw [h_scale_symm]
    have h_rearr : sumN N (fun j => (inv_sN * inv_sN) * (Phi s j * (Phi u j * c_w u)))
        = sumN N (fun j => ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u) := by
      apply sumN_ext
      intro j hj
      ring
    rw [h_rearr]
    rw [sumN_scale_r N (c_w u) (fun j => (inv_sN * inv_sN) * (Phi s j * Phi u j))]
    have h_gram : sumN N (fun j => (inv_sN * inv_sN) * (Phi s j * Phi u j))
        = gram_from_Phi N (inv_sN * inv_sN) Phi s u := by
      unfold gram_from_Phi
      exact sumN_scale_l N (inv_sN * inv_sN) (fun j => Phi s j * Phi u j)
    rw [h_gram]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by rw [h1]
    _ = inv_sN * (inv_sN * sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))) := by rw [h2]
    _ = (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by ring
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by exact h4

end V0111Cert
