import DMFTFoundations

noncomputable section

namespace V0157Cert

open DMFTFoundations

theorem v0157_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w : ℕ → ℝ) (s : ℕ) :
    inv_sN * sumN N
      (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
      = sumN S_cnt
        (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h_step1 :
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN N (fun j => inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
    apply sumN_ext
    intro j hj
    calc
      (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j
          = inv_sN * (Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)) := by ring
      _ = inv_sN * sumN S_cnt (fun u => Phi s j * (Phi u j * c_w u)) := by
            exact congrArg (fun x => inv_sN * x)
              (sumN_scale_l S_cnt (Phi s j) (fun u => Phi u j * c_w u)).symm
      _ = inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u) := by
            exact congrArg (fun x => inv_sN * x) (by
              apply sumN_ext
              intro u hu
              ring)
  have h_pull1 :
      inv_sN * sumN N (fun j => inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))
        = (inv_sN * inv_sN) *
            sumN N (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by
    calc
      inv_sN * sumN N (fun j => inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))
          = inv_sN * (inv_sN *
              sumN N (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))) := by
                exact congrArg (fun x => inv_sN * x)
                  (sumN_scale_l N inv_sN
                    (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)))
      _ = (inv_sN * inv_sN) *
            sumN N (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := by ring
  have h_swap :
      sumN N (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u))
        = sumN S_cnt (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
    exact sumN_comm N S_cnt (fun j u => (Phi s j * Phi u j) * c_w u)
  have h_factor :
      sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = (inv_sN * inv_sN) *
            sumN S_cnt (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
    unfold gram_from_Phi
    calc
      sumN S_cnt
          (fun u => ((inv_sN * inv_sN) * sumN N (fun j => Phi s j * Phi u j)) * c_w u)
          = sumN S_cnt
              (fun u => (inv_sN * inv_sN) *
                ((sumN N (fun j => Phi s j * Phi u j)) * c_w u)) := by
                apply sumN_ext
                intro u hu
                ring
      _ = (inv_sN * inv_sN) * sumN S_cnt
              (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u) := by
                exact sumN_scale_l S_cnt (inv_sN * inv_sN)
                  (fun u => (sumN N (fun j => Phi s j * Phi u j)) * c_w u)
      _ = (inv_sN * inv_sN) * sumN S_cnt
              (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
                exact congrArg (fun x => (inv_sN * inv_sN) * x) (by
                  apply sumN_ext
                  intro u hu
                  exact (sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)).symm)
  calc
    inv_sN * sumN N
        (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = inv_sN * sumN N
            (fun j => inv_sN * sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) :=
              congrArg (fun x => inv_sN * x) h_step1
    _ = (inv_sN * inv_sN) *
          sumN N (fun j => sumN S_cnt (fun u => (Phi s j * Phi u j) * c_w u)) := h_pull1
    _ = (inv_sN * inv_sN) *
          sumN S_cnt (fun u => sumN N (fun j => (Phi s j * Phi u j) * c_w u)) :=
              congrArg (fun x => (inv_sN * inv_sN) * x) h_swap
    _ = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) :=
              h_factor.symm

end V0157Cert

end
