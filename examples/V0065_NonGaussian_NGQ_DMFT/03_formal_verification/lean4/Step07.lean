import DMFTFoundations

noncomputable section

namespace V0065Cert

open DMFTFoundations

theorem v0065_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec) (s : ℕ)
    (hw : ∀ j, j < N →
      w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N
            (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          congr 1
          apply sumN_ext N
          intro j hj
          rw [hw j hj]
    _ = (inv_sN * inv_sN) * sumN N
          (fun j => sumN S_cnt (fun u => Phi s j * Phi u j * c_w u)) := by
          have hInner :
              sumN N
                (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
                = inv_sN * sumN N
                    (fun j => sumN S_cnt (fun u => Phi s j * Phi u j * c_w u)) := by
            rw [← sumN_scale_l N inv_sN
              (fun j => sumN S_cnt (fun u => Phi s j * Phi u j * c_w u))]
            apply sumN_ext N
            intro j hj
            have h1 :
                sumN S_cnt (fun u => Phi s j * Phi u j * c_w u)
                  = Phi s j * sumN S_cnt (fun u => Phi u j * c_w u) := by
              have hsplit :
                  sumN S_cnt (fun u => Phi s j * Phi u j * c_w u)
                    = sumN S_cnt (fun u => Phi s j * (Phi u j * c_w u)) := by
                apply sumN_ext S_cnt
                intro u hu
                ring
              rw [hsplit, sumN_scale_l S_cnt (Phi s j)
                (fun u => Phi u j * c_w u)]
            rw [h1]
            ring
          rw [hInner]
          ring
    _ = (inv_sN * inv_sN) * sumN S_cnt
          (fun u => sumN N (fun j => Phi s j * Phi u j * c_w u)) := by
          rw [sumN_comm N S_cnt
            (fun j u => Phi s j * Phi u j * c_w u)]
    _ = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          unfold gram_from_Phi
          rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => sumN N (fun j => Phi s j * Phi u j * c_w u))]
          apply sumN_ext S_cnt
          intro u hu
          have h2 :
              sumN N (fun j => Phi s j * Phi u j * c_w u)
                = (sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
            exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)
          rw [h2]
          ring

end V0065Cert
