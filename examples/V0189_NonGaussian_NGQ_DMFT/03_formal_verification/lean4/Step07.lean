import DMFTFoundations

noncomputable section

namespace V0189Cert
open DMFTFoundations

theorem v0189_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (s : ℕ)
    (w_vec c_w : Vec)
    (hw : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hw_term : ∀ j, w_vec j * Phi s j
      = inv_sN * sumN S_cnt (fun u => Phi s j * Phi u j * c_w u) := by
    intro j
    rw [hw j]
    have hscale :
        sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)
          = sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j :=
      sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)
    calc
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
          = inv_sN * (sumN S_cnt (fun u => Phi u j * c_w u) * Phi s j) := by
              ring
      _ = inv_sN * sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j) := by
              rw [← hscale]
      _ = inv_sN * sumN S_cnt (fun u => Phi s j * Phi u j * c_w u) := by
              have hsum :
                  sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)
                    = sumN S_cnt (fun u => Phi s j * Phi u j * c_w u) := by
                apply sumN_ext
                intro u hu
                ring
              rw [hsum]
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            inv_sN * sumN S_cnt (fun u => Phi s j * Phi u j * c_w u)) := by
          apply congrArg (fun x => inv_sN * x)
          apply sumN_ext
          intro j hj
          exact hw_term j
    _ = inv_sN * (inv_sN * sumN N (fun j =>
            sumN S_cnt (fun u => Phi s j * Phi u j * c_w u))) := by
          rw [sumN_scale_l]
    _ = (inv_sN * inv_sN) * sumN N (fun j =>
            sumN S_cnt (fun u => Phi s j * Phi u j * c_w u)) := by
          ring
    _ = (inv_sN * inv_sN) * sumN S_cnt (fun u =>
            sumN N (fun j => Phi s j * Phi u j * c_w u)) := by
          rw [sumN_comm N S_cnt (fun j u => Phi s j * Phi u j * c_w u)]
    _ = sumN S_cnt (fun u =>
            (inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi u j * c_w u)) := by
          rw [sumN_scale_l]
    _ = sumN S_cnt (fun u =>
            gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
          apply sumN_ext
          intro u hu
          have hmul :
              sumN N (fun j => Phi s j * Phi u j * c_w u)
                = sumN N (fun j => Phi s j * Phi u j) * c_w u := by
            exact sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)
          rw [hmul]
          unfold gram_from_Phi
          ring

end V0189Cert
