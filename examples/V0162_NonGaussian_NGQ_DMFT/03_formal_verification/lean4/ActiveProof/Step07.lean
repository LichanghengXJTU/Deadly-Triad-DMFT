import DMFTFoundations

noncomputable section

namespace V0162Cert

open DMFTFoundations

theorem v0162_ngq_step07_kernel_span_projection
    (N S_cnt s : ℕ) (inv_sN : ℝ) (Phi : Mat) (c_w w_vec : Vec)
    (hw : ∀ j : ℕ, w_vec j = inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN S_cnt (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  unfold gram_from_Phi
  have hrewrite :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = inv_sN * sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    apply congrArg (fun x => inv_sN * x)
    apply sumN_ext N
    intro j hj
    rw [hw j]
  rw [hrewrite]
  have hscale :
      sumN N (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = inv_sN * sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j) := by
    have hfun :
        (fun j => (inv_sN * sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = (fun j => inv_sN * ((sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)) := by
      funext j
      ring
    rw [hfun]
    exact sumN_scale_l N inv_sN (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
  rw [hscale]
  have hcomm :
      sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
        = sumN S_cnt (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    have hstep1 :
        sumN N (fun j => (sumN S_cnt (fun u => Phi u j * c_w u)) * Phi s j)
          = sumN N (fun j => sumN S_cnt (fun u => (Phi u j * c_w u) * Phi s j)) := by
      apply sumN_ext N
      intro j hj
      exact (sumN_scale_r S_cnt (Phi s j) (fun u => Phi u j * c_w u)).symm
    rw [hstep1]
    rw [sumN_comm N S_cnt (fun j u => (Phi u j * c_w u) * Phi s j)]
    apply sumN_ext S_cnt
    intro u hu
    have hinner :
        sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
      have hfun :
          (fun j => (Phi u j * c_w u) * Phi s j)
            = (fun j => c_w u * (Phi s j * Phi u j)) := by
        funext j
        ring
      rw [hfun]
      exact sumN_scale_l N (c_w u) (fun j => Phi s j * Phi u j)
    rw [hinner]
  rw [hcomm]
  let A : ℕ → ℝ := fun u => sumN N (fun j => Phi s j * Phi u j)
  calc
    inv_sN * (inv_sN * sumN S_cnt (fun u => c_w u * A u))
        = (inv_sN * inv_sN) * sumN S_cnt (fun u => c_w u * A u) := by
          ring
    _ = sumN S_cnt (fun u => (inv_sN * inv_sN) * (c_w u * A u)) := by
          exact (sumN_scale_l S_cnt (inv_sN * inv_sN) (fun u => c_w u * A u)).symm
    _ = sumN S_cnt (fun u => ((inv_sN * inv_sN) * A u) * c_w u) := by
          apply sumN_ext S_cnt
          intro u hu
          ring

end V0162Cert
