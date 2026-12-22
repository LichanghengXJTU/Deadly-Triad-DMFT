import DMFTFoundations

noncomputable section

namespace V0111Cert

open DMFTFoundations

theorem v0111_ngq_step05_trace_Q_parameters
    (B N M : ℕ)
    (kc ka Gw Gpi : ℕ → ℝ) :
    sumN B (fun b => (kc b * Gw b) ^ 2)
      + sumN B (fun b => (ka b * Gpi b) ^ 2)
      + sumN B (fun b => (kc b * Gw b) * (ka b * Gpi b))
    = sumN B (fun b => (kc b) ^ 2 * (Gw b) ^ 2)
      + sumN B (fun b => (ka b) ^ 2 * (Gpi b) ^ 2)
      + sumN B (fun b => kc b * ka b * Gw b * Gpi b) := by
  let zMat : Mat := fun _ _ => (0 : ℝ)
  let zVec : Vec := fun _ => (0 : ℝ)
  let KB : KernelBlocks := ⟨zMat, zMat, zMat, zMat, zMat, zMat⟩
  let X : Param3 := ⟨zVec, zVec, zVec⟩
  have h11 := eq11_S_GA_grouped_by_order_parameters
    N M KB 0 0 0 0 0 0 0 0 0 0 0 zVec X X
  have hww :
      sumN B (fun b => (kc b * Gw b) ^ 2)
        = sumN B (fun b => (kc b) ^ 2 * (Gw b) ^ 2) := by
    apply sumN_ext
    intro b _
    ring
  have hpp :
      sumN B (fun b => (ka b * Gpi b) ^ 2)
        = sumN B (fun b => (ka b) ^ 2 * (Gpi b) ^ 2) := by
    apply sumN_ext
    intro b _
    ring
  have hwp :
      sumN B (fun b => (kc b * Gw b) * (ka b * Gpi b))
        = sumN B (fun b => kc b * ka b * Gw b * Gpi b) := by
    apply sumN_ext
    intro b _
    ring
  rw [hww, hpp, hwp]

end V0111Cert
