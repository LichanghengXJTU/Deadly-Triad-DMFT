import DMFTFoundations

noncomputable section

namespace V0038Cert

open DMFTFoundations

def step07_matVec (n : ℕ) (A : Mat) (x : Vec) : Vec :=
  fun s => sumN n (fun t => A s t * x t)

def step07_transposeVec (n : ℕ) (inv_n : ℝ) (Phi : Mat) (c : Vec) : Vec :=
  fun j => inv_n * sumN n (fun i => Phi i j * c i)

def step07_phiVec (n : ℕ) (inv_n : ℝ) (Phi : Mat) (w : Vec) : Vec :=
  fun i => inv_n * sumN n (fun j => Phi i j * w j)

def step07_etaField (n : ℕ) (inv_n : ℝ) (Psi : Mat) (c : Vec) : Vec :=
  fun i => 1 + step07_phiVec n inv_n Psi (step07_transposeVec n inv_n Psi c) i

theorem v0038_step07_causal_saddle_reduction
    (N M : ℕ) (KB : KernelBlocks) (Phi Psi : Mat)
    (pC pX pXhat : Param4)
    (inv_sN inv_sM B_r : ℝ)
    (gamma kw kpi kmu acw acpi acmu yD ytau Fw Fpi Fmu : ℝ)
    (Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm : ℝ)
    (LUwd LUwt LUpd LUpt LUmd LUmt : ℝ)
    (w_R : Vec) :
    let OP0 := zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    let L0 := zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt
    let Kw := gram_from_Phi N (inv_sN ^ 2) Phi
    let Km := gram_from_Phi M (inv_sM ^ 2) Psi
    S_collective_pair B_r OP0 L0 = 0 ∧
    dot N (fun _ => (0 : ℝ)) w_R = 0 ∧
    (∀ s, step07_phiVec N inv_sN Phi (step07_transposeVec N inv_sN Phi pC.p4_w) s =
           step07_matVec N Kw pC.p4_w s) ∧
    (∀ s, step07_phiVec M inv_sM Psi (step07_transposeVec M inv_sM Psi pC.p4_pi) s =
           step07_matVec M Km pC.p4_pi s) ∧
    (∀ s, step07_phiVec M inv_sM Psi (step07_transposeVec M inv_sM Psi pC.p4_mu) s =
           step07_matVec M Km pC.p4_mu s) ∧
    (∀ s, step07_etaField M inv_sM Psi pC.p4_aux s =
           1 + step07_matVec M Km pC.p4_aux s) := by
  dsimp only
  have h16 := eq16_causal_saddle_traj_and_susceptibility_reduction
    N M KB
    B_r inv_sN inv_sM gamma kw kpi kmu acw acpi acmu yD ytau Fw Fpi Fmu
    Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm
    LUwd LUwt LUpd LUpt LUmd LUmt
    w_R
    (Param3.mk pX.p4_w pX.p4_pi pX.p4_mu)
    (Param3.mk pXhat.p4_w pXhat.p4_pi pXhat.p4_mu)
  have hpair : S_collective_pair B_r
      (zero_U_OP Hdd Hdt Htt Qww Qpp Qmm Qwp Qwm Qpm)
      (zero_LQ_LH_Conj LUwd LUwt LUpd LUpt LUmd LUmt) = 0 := by
    exact h16.2.1
  have hproj : ∀ (n : ℕ) (inv : ℝ) (Phi0 : Mat) (c : Vec) (s : ℕ),
      step07_phiVec n inv Phi0 (step07_transposeVec n inv Phi0 c) s =
        step07_matVec n (gram_from_Phi n (inv ^ 2) Phi0) c s := by
    intro n inv Phi0 c s
    let X : ℕ → ℝ := fun j => sumN n (fun i => Phi0 i j * c i)
    let G : ℕ → ℝ := fun i => sumN n (fun j => Phi0 s j * Phi0 i j)
    have hswap : sumN n (fun j => Phi0 s j * X j)
        = sumN n (fun i => G i * c i) := by
      calc
        sumN n (fun j => Phi0 s j * X j)
            = sumN n (fun j => sumN n (fun i => Phi0 s j * (Phi0 i j * c i))) := by
                apply sumN_ext
                intro j hj
                exact (sumN_scale_l n (Phi0 s j) (fun i => Phi0 i j * c i)).symm
        _ = sumN n (fun i => sumN n (fun j => Phi0 s j * (Phi0 i j * c i))) := by
                rw [sumN_comm n n (fun j i => Phi0 s j * (Phi0 i j * c i))]
        _ = sumN n (fun i => G i * c i) := by
                apply sumN_ext
                intro i hi
                calc
                  sumN n (fun j => Phi0 s j * (Phi0 i j * c i))
                      = sumN n (fun j => (Phi0 s j * Phi0 i j) * c i) := by
                          apply sumN_ext
                          intro j hj
                          ring
                  _ = G i * c i := by
                          rw [sumN_scale_r n (c i) (fun j => Phi0 s j * Phi0 i j)]
    have hstep : sumN n (fun j => Phi0 s j * (inv * X j))
        = inv * sumN n (fun j => Phi0 s j * X j) := by
      calc
        sumN n (fun j => Phi0 s j * (inv * X j))
            = sumN n (fun j => inv * (Phi0 s j * X j)) := by
                apply sumN_ext
                intro j hj
                ring
        _ = inv * sumN n (fun j => Phi0 s j * X j) := by
                rw [sumN_scale_l n inv (fun j => Phi0 s j * X j)]
    calc
      step07_phiVec n inv Phi0 (step07_transposeVec n inv Phi0 c) s
          = inv * sumN n (fun j => Phi0 s j * (inv * X j)) := rfl
      _ = inv * (inv * sumN n (fun j => Phi0 s j * X j)) := by rw [hstep]
      _ = inv ^ 2 * sumN n (fun j => Phi0 s j * X j) := by ring
      _ = inv ^ 2 * sumN n (fun i => G i * c i) := by rw [hswap]
      _ = sumN n (fun i => (inv ^ 2 * G i) * c i) := by
            rw [← sumN_scale_l n (inv ^ 2) (fun i => G i * c i)]
            apply sumN_ext
            intro i hi
            ring
      _ = step07_matVec n (gram_from_Phi n (inv ^ 2) Phi0) c s := rfl
  refine ⟨hpair, dot_zero_l N w_R, ?_, ?_, ?_, ?_⟩
  · intro s
    exact hproj N inv_sN Phi pC.p4_w s
  · intro s
    exact hproj M inv_sM Psi pC.p4_pi s
  · intro s
    exact hproj M inv_sM Psi pC.p4_mu s
  · intro s
    unfold step07_etaField
    rw [hproj M inv_sM Psi pC.p4_aux s]

end V0038Cert
