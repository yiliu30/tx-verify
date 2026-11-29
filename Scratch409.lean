import Intel.Fp32Value
namespace IntelGpu
set_option maxRecDepth 1000000 in
example : f32Exp (fp32Mul f32Three f32Three) = 130 := by decide
set_option maxRecDepth 1000000 in
example : f32Frac (fp32Mul f32Three f32Three) = 2^20 := by decide
end IntelGpu
