import DMFTFoundations

noncomputable section

namespace V0101Cert

open DMFTFoundations

theorem v0101_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (s : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec)
    (hw : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N
            (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
          apply congrArg (fun x => inv_sN * x)
          apply sumN_ext N
          intro j hj
          rw [hw j]
    _ = sumN N
          (fun j => inv_sN *
            ((inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
          rw [← sumN_scale_l N inv_sN
            (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)]
    _ = sumN N
          (fun j => (inv_sN * inv_sN) *
            (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j)) := by
          apply sumN_ext N
          intro j hj
          ring
    _ = sumN N
          (fun j => (inv_sN * inv_sN) *
            sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
          apply sumN_ext N
          intro j hj
          rw [← sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)]
    _ = sumN N
          (fun j => sumN S_cnt
            (fun u => (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j))) := by
          apply sumN_ext N
          intro j hj
          rw [← sumN_scale_l S_cnt (inv_sN * inv_sN)
            (fun u => (Phi u j * c_w u) * Phi s j)]
    _ = sumN S_cnt
          (fun u => sumN N
            (fun j => (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j))) := by
          rw [sumN_comm N S_cnt]
    _ = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext S_cnt
          intro u hu
          have hinner :
              sumN N (fun j => (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j))
                = ((inv_sN * inv_sN) *
                    sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
            calc
              sumN N (fun j => (inv_sN * inv_sN) * ((Phi u j * c_w u) * Phi s j))
                  = sumN N (fun j =>
                      ((inv_sN * inv_sN) * (Phi s j * Phi u j)) * c_w u) := by
                    apply sumN_ext N
                    intro j hj
                    ring
              _ = (sumN N (fun j =>
                      (inv_sN * inv_sN) * (Phi s j * Phi u j))) * c_w u := by
                    rw [sumN_scale_r N (c_w u)
                      (fun j => (inv_sN * inv_sN) * (Phi s j * Phi u j))]
              _ = ((inv_sN * inv_sN) *
                    sumN N (fun j => Phi s j * Phi u j)) * c_w u := by
                    rw [sumN_scale_l N (inv_sN * inv_sN)
                      (fun j => Phi s j * Phi u j)]
          rw [hinner]
          rfl

end V0101Cert
