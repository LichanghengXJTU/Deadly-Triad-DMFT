import DMFTFoundations

noncomputable section

namespace V0098Cert

open DMFTFoundations

theorem v0098_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hproj : ∀ j, j < N → w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j) =
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hstep1 :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply congrArg (fun z : ℝ => inv_sN * z)
    apply sumN_ext
    intro j hj
    rw [hproj j hj]
  have hstep2 :
      inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
    have hinner :
        sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = inv_sN * sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by
      rw [← sumN_scale_l N inv_sN (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))]
      apply sumN_ext
      intro j hj
      ring
    rw [hinner]
    ring
  have hstep3 :
      (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
        = (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
    apply congrArg (fun z : ℝ => (inv_sN * inv_sN) * z)
    calc
      sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))
          = sumN N (fun j => sumN S_cnt (fun u => Phi s j * (Phi u j * c_w u))) := by
              apply sumN_ext
              intro j hj
              rw [← sumN_scale_l S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
      _ = sumN S_cnt (fun u => sumN N (fun j => Phi s j * (Phi u j * c_w u))) := by
              rw [sumN_comm N S_cnt (fun j u => Phi s j * (Phi u j * c_w u))]
      _ = sumN S_cnt (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u) := by
              apply sumN_ext
              intro u hu
              rw [← sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
              apply sumN_ext
              intro j hj
              ring
  have hstep4 :
      (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)
        = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
    rw [← sumN_scale_l S_cnt (inv_sN * inv_sN) (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u)]
    apply sumN_ext
    intro u hu
    unfold gram_from_Phi
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := hstep1
    _ = (inv_sN * inv_sN) * sumN N (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := hstep2
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u => sumN N (fun j => Phi s j * Phi u j) * c_w u) := hstep3
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := hstep4

end V0098Cert
