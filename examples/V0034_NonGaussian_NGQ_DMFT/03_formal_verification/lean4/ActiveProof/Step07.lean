import DMFTFoundations
noncomputable section
namespace V0034Cert
open DMFTFoundations

theorem v0034_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ) (Phi : Mat) (w_vec c_w : Vec)
    (hw : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j =>
            sumN S_cnt (fun u => (inv_sN * (Phi u j * c_w u)) * Phi s j)) := by
    apply sumN_ext
    intro j _
    rw [hw j]
    calc
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
          = (sumN S_cnt (fun u => inv_sN * (Phi u j * c_w u))) * Phi s j := by
              exact congrArg (fun x => x * Phi s j)
                (sumN_scale_l S_cnt inv_sN (fun u => Phi u j * c_w u)).symm
      _ = sumN S_cnt (fun u => (inv_sN * (Phi u j * c_w u)) * Phi s j) := by
              exact (sumN_scale_r S_cnt (Phi s j)
                (fun u => inv_sN * (Phi u j * c_w u))).symm
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j =>
            sumN S_cnt (fun u => (inv_sN * (Phi u j * c_w u)) * Phi s j)) := by
            rw [h1]
    _ = inv_sN * sumN S_cnt (fun u =>
            sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j)) := by
            exact congrArg (fun x => inv_sN * x)
              (sumN_comm N S_cnt
                (fun j u => (inv_sN * (Phi u j * c_w u)) * Phi s j))
    _ = sumN S_cnt (fun u =>
            inv_sN * sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j)) := by
            exact (sumN_scale_l S_cnt inv_sN
              (fun u => sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j))).symm
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
            apply sumN_ext
            intro u _
            have hinner :
                sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j)
                  = (inv_sN * c_w u) * sumN N (fun j => Phi u j * Phi s j) := by
              calc
                sumN N (fun j => (inv_sN * (Phi u j * c_w u)) * Phi s j)
                    = sumN N (fun j => (inv_sN * c_w u) * (Phi u j * Phi s j)) := by
                        apply sumN_ext
                        intro j _
                        ring
                _ = (inv_sN * c_w u) * sumN N (fun j => Phi u j * Phi s j) := by
                        exact sumN_scale_l N (inv_sN * c_w u)
                          (fun j => Phi u j * Phi s j)
            have hcomm :
                sumN N (fun j => Phi u j * Phi s j)
                  = sumN N (fun j => Phi s j * Phi u j) := by
              apply sumN_ext
              intro j _
              ring
            rw [hinner, hcomm]
            unfold gram_from_Phi
            ring
end V0034Cert
end
