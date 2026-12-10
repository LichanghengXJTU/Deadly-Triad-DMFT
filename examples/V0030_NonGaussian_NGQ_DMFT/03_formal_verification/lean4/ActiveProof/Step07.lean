import DMFTFoundations

noncomputable section
namespace V0030Cert
open DMFTFoundations

structure step07_Mat2 where
  m00 : ℝ
  m01 : ℝ
  m10 : ℝ
  m11 : ℝ

structure step07_Vec2 where
  v0 : ℝ
  v1 : ℝ

def step07_mat2Mul (A B : step07_Mat2) : step07_Mat2 :=
  { m00 := A.m00 * B.m00 + A.m01 * B.m10
    m01 := A.m00 * B.m01 + A.m01 * B.m11
    m10 := A.m10 * B.m00 + A.m11 * B.m10
    m11 := A.m10 * B.m01 + A.m11 * B.m11 }

def step07_mat2Transpose (A : step07_Mat2) : step07_Mat2 :=
  { m00 := A.m00
    m01 := A.m10
    m10 := A.m01
    m11 := A.m11 }

def step07_mat2MulVec (A : step07_Mat2) (v : step07_Vec2) : step07_Vec2 :=
  { v0 := A.m00 * v.v0 + A.m01 * v.v1
    v1 := A.m10 * v.v0 + A.m11 * v.v1 }

def step07_kdiag (a b : ℝ) : step07_Mat2 :=
  { m00 := a, m01 := 0, m10 := 0, m11 := b }

def step07_kdiagInv (a b : ℝ) : step07_Mat2 :=
  { m00 := (a * a)⁻¹, m01 := 0, m10 := 0, m11 := (b * b)⁻¹ }

def step07_vec2 (x y : ℝ) : step07_Vec2 :=
  { v0 := x, v1 := y }

theorem v0030_ngq_step07_kernel_span_projection
    (a b x y : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ((step07_mat2MulVec
      (step07_mat2Mul (step07_kdiag a b)
        (step07_mat2Mul (step07_kdiagInv a b)
          (step07_mat2Mul (step07_mat2Transpose (step07_kdiag a b)) (step07_kdiag a b))))
      (step07_vec2 x y)).v0,
     (step07_mat2MulVec
      (step07_mat2Mul (step07_kdiag a b)
        (step07_mat2Mul (step07_kdiagInv a b)
          (step07_mat2Mul (step07_mat2Transpose (step07_kdiag a b)) (step07_kdiag a b))))
      (step07_vec2 x y)).v1)
    = ((step07_mat2MulVec (step07_kdiag a b) (step07_vec2 x y)).v0,
       (step07_mat2MulVec (step07_kdiag a b) (step07_vec2 x y)).v1) := by
  have haa : a * a ≠ 0 := mul_ne_zero ha ha
  have hbb : b * b ≠ 0 := mul_ne_zero hb hb
  apply Prod.ext
  · simp only [step07_mat2MulVec, step07_mat2Mul, step07_mat2Transpose,
      step07_kdiag, step07_kdiagInv, step07_vec2, mul_zero, zero_mul,
      add_zero, zero_add] <;>
      field_simp [ha, hb, haa, hbb] <;> ring
  · simp only [step07_mat2MulVec, step07_mat2Mul, step07_mat2Transpose,
      step07_kdiag, step07_kdiagInv, step07_vec2, mul_zero, zero_mul,
      add_zero, zero_add] <;>
      field_simp [ha, hb, haa, hbb] <;> ring

end V0030Cert
end
