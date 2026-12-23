import DMFTFoundations

noncomputable section

namespace V0193Cert

open DMFTFoundations

theorem v0193_ngq_step07_kernel_span_projection
    (N S_cnt : ℕ) (Phi : Mat) (c_w w_vec : Vec) (inv_sN : ℝ) (s : ℕ)
    (hw : ∀ j, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have hw_expand :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N
            (fun j => inv_sN *
              (Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))) := by
    apply sumN_ext
    intro j _
    rw [hw j]
    ring
  have hstep1 :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) *
            sumN N
              (fun j => Phi s j *
                sumN S_cnt (fun u => Phi u j * c_w u)) := by
    rw [hw_expand,
      sumN_scale_l N inv_sN
        (fun j => Phi s j * sumN S_cnt (fun u => Phi u j * c_w u))]
    ring
  have hinner :
      sumN N
          (fun j => Phi s j *
            sumN S_cnt (fun u => Phi u j * c_w u))
        = sumN S_cnt
            (fun u => sumN N
              (fun j => (Phi s j * Phi u j) * c_w u)) := by
    have hpoint : ∀ j,
        Phi s j * sumN S_cnt (fun u => Phi u j * c_w u)
          = sumN S_cnt
              (fun u => Phi s j * (Phi u j * c_w u)) := by
      intro j
      exact (sumN_scale_l S_cnt (Phi s j)
        (fun u => Phi u j * c_w u)).symm
    rw [show
      sumN N
          (fun j => Phi s j *
            sumN S_cnt (fun u => Phi u j * c_w u))
        = sumN N
            (fun j => sumN S_cnt
              (fun u => Phi s j * (Phi u j * c_w u))) from by
      apply sumN_ext
      intro j _
      exact hpoint j]
    rw [sumN_comm N S_cnt
      (fun j u => Phi s j * (Phi u j * c_w u))]
    apply sumN_ext
    intro u _
    apply sumN_ext
    intro j _
    ring
  calc
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) *
            sumN N
              (fun j => Phi s j *
                sumN S_cnt (fun u => Phi u j * c_w u)) := hstep1
    _ = (inv_sN * inv_sN) *
          sumN S_cnt
            (fun u => sumN N
              (fun j => (Phi s j * Phi u j) * c_w u)) := by
        rw [hinner]
    _ = sumN S_cnt
          (fun u => (inv_sN * inv_sN) *
            sumN N (fun j => (Phi s j * Phi u j) * c_w u)) := by
        exact (sumN_scale_l S_cnt (inv_sN * inv_sN)
          (fun u => sumN N
            (fun j => (Phi s j * Phi u j) * c_w u))).symm
    _ = sumN S_cnt
          (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
        apply sumN_ext
        intro u _
        rw [sumN_scale_r N (c_w u) (fun j => Phi s j * Phi u j)]
        unfold gram_from_Phi
        ring

end V0193Cert
