import Load

/-! Exact equality with the short approach on the whole protected region. -/
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
open Lift FreeTurn Reachability Peel
variable {m k j : Nat} {p q r s : Pose} {f g u : Tape}
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

private theorem v0 (d : Split m) (hc : d.c < m) :
    b111 d (-5, 0) = Peel.reduced m (-5, 0) - debit d (-5, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v1 (d : Split m) (hc : d.c < m) :
    b111 d (-5, 1) = Peel.reduced m (-5, 1) - debit d (-5, 1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v2 (d : Split m) (hc : d.c < m) :
    b111 d (-4, -3) = Peel.reduced m (-4, -3) - debit d (-4, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v3 (d : Split m) (hc : d.c < m) :
    b111 d (-4, -2) = Peel.reduced m (-4, -2) - debit d (-4, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v4 (d : Split m) (hc : d.c < m) :
    b111 d (-4, -1) = Peel.reduced m (-4, -1) - debit d (-4, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v5 (d : Split m) (hc : d.c < m) :
    b111 d (-4, 0) = Peel.reduced m (-4, 0) - debit d (-4, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v6 (d : Split m) (hc : d.c < m) :
    b111 d (-4, 1) = Peel.reduced m (-4, 1) - debit d (-4, 1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v7 (d : Split m) (hc : d.c < m) :
    b111 d (-3, -4) = Peel.reduced m (-3, -4) - debit d (-3, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v8 (d : Split m) (hc : d.c < m) :
    b111 d (-3, -3) = Peel.reduced m (-3, -3) - debit d (-3, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v9 (d : Split m) (hc : d.c < m) :
    b111 d (-3, -2) = Peel.reduced m (-3, -2) - debit d (-3, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v10 (d : Split m) (hc : d.c < m) :
    b111 d (-3, -1) = Peel.reduced m (-3, -1) - debit d (-3, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v11 (d : Split m) (hc : d.c < m) :
    b111 d (-3, 0) = Peel.reduced m (-3, 0) - debit d (-3, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v12 (d : Split m) (hc : d.c < m) :
    b111 d (-2, -5) = Peel.reduced m (-2, -5) - debit d (-2, -5) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v13 (d : Split m) (hc : d.c < m) :
    b111 d (-2, -4) = Peel.reduced m (-2, -4) - debit d (-2, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v14 (d : Split m) (hc : d.c < m) :
    b111 d (-2, -3) = Peel.reduced m (-2, -3) - debit d (-2, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v15 (d : Split m) (hc : d.c < m) :
    b111 d (-2, -2) = Peel.reduced m (-2, -2) - debit d (-2, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v16 (d : Split m) (hc : d.c < m) :
    b111 d (-2, -1) = Peel.reduced m (-2, -1) - debit d (-2, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v17 (d : Split m) (hc : d.c < m) :
    b111 d (-2, 0) = Peel.reduced m (-2, 0) - debit d (-2, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v18 (d : Split m) (hc : d.c < m) :
    b111 d (-1, -5) = Peel.reduced m (-1, -5) - debit d (-1, -5) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v19 (d : Split m) (hc : d.c < m) :
    b111 d (-1, -4) = Peel.reduced m (-1, -4) - debit d (-1, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v20 (d : Split m) (hc : d.c < m) :
    b111 d (-1, -3) = Peel.reduced m (-1, -3) - debit d (-1, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v21 (d : Split m) (hc : d.c < m) :
    b111 d (-1, -2) = Peel.reduced m (-1, -2) - debit d (-1, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v22 (d : Split m) (hc : d.c < m) :
    b111 d (-1, -1) = Peel.reduced m (-1, -1) - debit d (-1, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v23 (d : Split m) (hc : d.c < m) :
    b111 d (-1, 0) = Peel.reduced m (-1, 0) - debit d (-1, 0) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v24 (d : Split m) (hc : d.c < m) :
    b111 d (0, -4) = Peel.reduced m (0, -4) - debit d (0, -4) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v25 (d : Split m) (hc : d.c < m) :
    b111 d (0, -3) = Peel.reduced m (0, -3) - debit d (0, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v26 (d : Split m) (hc : d.c < m) :
    b111 d (0, -2) = Peel.reduced m (0, -2) - debit d (0, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v27 (d : Split m) (hc : d.c < m) :
    b111 d (1, -3) = Peel.reduced m (1, -3) - debit d (1, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v28 (d : Split m) (hc : d.c < m) :
    b111 d (1, -2) = Peel.reduced m (1, -2) - debit d (1, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v29 (d : Split m) (hc : d.c < m) :
    b111 d (1, -1) = Peel.reduced m (1, -1) - debit d (1, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v30 (d : Split m) (hc : d.c < m) :
    b111 d (2, -3) = Peel.reduced m (2, -3) - debit d (2, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v31 (d : Split m) (hc : d.c < m) :
    b111 d (2, -2) = Peel.reduced m (2, -2) - debit d (2, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v32 (d : Split m) (hc : d.c < m) :
    b111 d (2, -1) = Peel.reduced m (2, -1) - debit d (2, -1) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v33 (d : Split m) (hc : d.c < m) :
    b111 d (3, -3) = Peel.reduced m (3, -3) - debit d (3, -3) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

private theorem v34 (d : Split m) (hc : d.c < m) :
    b111 d (3, -2) = Peel.reduced m (3, -2) - debit d (3, -2) := by
  have ha := d.aa
  have hb := d.bb
  have hd := d.cc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, debit, square] <;> omega

theorem value (d : Split m) (hc : d.c < m) (x : Cell) :
    b111 d x = Peel.reduced m x - debit d x := by
  by_cases e0 : x = (-5, 0)
  · subst x; exact v0 d hc
  by_cases e1 : x = (-5, 1)
  · subst x; exact v1 d hc
  by_cases e2 : x = (-4, -3)
  · subst x; exact v2 d hc
  by_cases e3 : x = (-4, -2)
  · subst x; exact v3 d hc
  by_cases e4 : x = (-4, -1)
  · subst x; exact v4 d hc
  by_cases e5 : x = (-4, 0)
  · subst x; exact v5 d hc
  by_cases e6 : x = (-4, 1)
  · subst x; exact v6 d hc
  by_cases e7 : x = (-3, -4)
  · subst x; exact v7 d hc
  by_cases e8 : x = (-3, -3)
  · subst x; exact v8 d hc
  by_cases e9 : x = (-3, -2)
  · subst x; exact v9 d hc
  by_cases e10 : x = (-3, -1)
  · subst x; exact v10 d hc
  by_cases e11 : x = (-3, 0)
  · subst x; exact v11 d hc
  by_cases e12 : x = (-2, -5)
  · subst x; exact v12 d hc
  by_cases e13 : x = (-2, -4)
  · subst x; exact v13 d hc
  by_cases e14 : x = (-2, -3)
  · subst x; exact v14 d hc
  by_cases e15 : x = (-2, -2)
  · subst x; exact v15 d hc
  by_cases e16 : x = (-2, -1)
  · subst x; exact v16 d hc
  by_cases e17 : x = (-2, 0)
  · subst x; exact v17 d hc
  by_cases e18 : x = (-1, -5)
  · subst x; exact v18 d hc
  by_cases e19 : x = (-1, -4)
  · subst x; exact v19 d hc
  by_cases e20 : x = (-1, -3)
  · subst x; exact v20 d hc
  by_cases e21 : x = (-1, -2)
  · subst x; exact v21 d hc
  by_cases e22 : x = (-1, -1)
  · subst x; exact v22 d hc
  by_cases e23 : x = (-1, 0)
  · subst x; exact v23 d hc
  by_cases e24 : x = (0, -4)
  · subst x; exact v24 d hc
  by_cases e25 : x = (0, -3)
  · subst x; exact v25 d hc
  by_cases e26 : x = (0, -2)
  · subst x; exact v26 d hc
  by_cases e27 : x = (1, -3)
  · subst x; exact v27 d hc
  by_cases e28 : x = (1, -2)
  · subst x; exact v28 d hc
  by_cases e29 : x = (1, -1)
  · subst x; exact v29 d hc
  by_cases e30 : x = (2, -3)
  · subst x; exact v30 d hc
  by_cases e31 : x = (2, -2)
  · subst x; exact v31 d hc
  by_cases e32 : x = (2, -1)
  · subst x; exact v32 d hc
  by_cases e33 : x = (3, -3)
  · subst x; exact v33 d hc
  by_cases e34 : x = (3, -2)
  · subst x; exact v34 d hc
  simp [b111, b110, b109, b108, b107, b106, b105, b104, b103, b102, b101, b100, b99, b98, b97, b96, b95, b94, b93, b92, b91, b90, b89, b88, b87, b86, b85, b84, b83, b82, b81, b80, b79, b78, b77, b76, b75, b74, b73, b72, b71, b70, b69, b68, b67, b66, b65, b64, b63, b62, b61, b60, b59, b58, b57, b56, b55, b54, b53, b52, b51, b50, b49, b48, b47, b46, b45, b44, b43, b42, b41, b40, b39, b38, b37, b36, b35, b34, b33, b32, b31, b30, b29, b28, b27, b26, b25, b24, b23, b22, b21, b20, b19, b18, b17, b16, b15, b14, b13, b12, b11, b10, b9, b8, b7, b6, b5, b4, b3, b2, b1, b0, quad, put, Peel.reduced, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29, e30, e31, e32, e33, e34]

theorem target (d : Split m) (hc : d.c < m) (x : Cell) (z : zone x) :
    b111 d x = s14 d x := by
  rw [value d hc, ← (stencil d x z).2, Nat.add_sub_cancel]

#print axioms target
end TurmiteLean.Highways.SingleRight.Second.Atlas.Boundary
