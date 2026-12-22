import DMFTFoundations

noncomputable section

namespace V0032Cert

open DMFTFoundations

theorem v0032_ngq_step07_kernel_span_projection
    (N B : Nat) (inv_sN : Real) (Phi : Mat) (c_w : Vec) (w_vec : Vec) (s : Nat)
    (hw : forall j, w_vec j = inv_sN * sumN B (fun u => Phi u j * c_w u)) :
    inv_sN * sumN N (fun j => w_vec j * Phi s j)
      = sumN B (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u) := by
  have h1 :
      sumN N (fun j => w_vec j * Phi s j)
        = sumN N (fun j => inv_sN * (sumN B (fun u => Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j _
    rw [hw j]
    ring
  have h2 :
      sumN N (fun j => inv_sN * (sumN B (fun u => Phi u j * c_w u) * Phi s j))
        = inv_sN * sumN N (fun j => sumN B (fun u => Phi u j * c_w u) * Phi s j) := by
    exact sumN_scale_l N inv_sN
      (fun j => sumN B (fun u => Phi u j * c_w u) * Phi s j)
  have h3a :
      sumN N (fun j => sumN B (fun u => Phi u j * c_w u) * Phi s j)
        = sumN N (fun j => sumN B (fun u => (Phi u j * c_w u) * Phi s j)) := by
    apply sumN_ext
    intro j _
    exact (sumN_scale_r B (Phi s j) (fun u => Phi u j * c_w u)).symm
  have h3b :
      sumN N (fun j => sumN B (fun u => (Phi u j * c_w u) * Phi s j))
        = sumN B (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j)) := by
    exact sumN_comm N B (fun j u => (Phi u j * c_w u) * Phi s j)
  have h4 :
      forall u,
        sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
    intro u
    calc
      sumN N (fun j => (Phi u j * c_w u) * Phi s j)
          = sumN N (fun j => c_w u * (Phi s j * Phi u j)) := by
              apply sumN_ext
              intro j _
              ring
      _ = c_w u * sumN N (fun j => Phi s j * Phi u j) := by
              exact sumN_scale_l N (c_w u) (fun j => Phi s j * Phi u j)
  have h5 :
      sumN B (fun u => sumN N (fun j => (Phi u j * c_w u) * Phi s j))
        = sumN B (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    apply sumN_ext
    intro u _
    exact h4 u
  have hgram :
      forall u,
        gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u
          = (inv_sN * inv_sN) * (c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    intro u
    unfold gram_from_Phi
    ring
  have hR :
      sumN B (fun u => gram_from_Phi N (inv_sN * inv_sN) Phi s u * c_w u)
        = sumN B (fun u => (inv_sN * inv_sN) * (c_w u * sumN N (fun j => Phi s j * Phi u j))) := by
    apply sumN_ext
    intro u _
    exact hgram u
  have hR2 :
      sumN B (fun u => (inv_sN * inv_sN) * (c_w u * sumN N (fun j => Phi s j * Phi u j)))
        = (inv_sN * inv_sN) * sumN B (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    exact sumN_scale_l B (inv_sN * inv_sN)
      (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j))
  have Lfinal :
      inv_sN * sumN N (fun j => w_vec j * Phi s j)
        = (inv_sN * inv_sN) * sumN B (fun u => c_w u * sumN N (fun j => Phi s j * Phi u j)) := by
    rw [h1, h2, h3a, h3b, h5]
    ring
  exact Lfinal.trans (hR.trans hR2).symm

end V0032Cert
