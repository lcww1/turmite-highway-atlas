import Block788
import Block844
import Block3912
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open Reachability
namespace Competing
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def rule788 := Lift.literal 258 [13, 28, 43, 58, 73, 87, 88, 89, 92, 94, 98, 99, 100, 101, 105, 106, 107, 109, 110, 113, 114, 116, 117, 126, 127, 129, 133, 134, 135, 140, 141, 143, 145, 150, 151, 153, 154, 160, 168, 169, 174, 178, 179, 181, 182, 184, 188, 189, 193, 194, 195, 196, 198, 199, 200, 202, 204, 205, 209, 211, 214, 216, 217, 223, 224, 225, 228, 234, 235, 236, 237, 240, 245, 246, 248, 252, 253, 255, 256, 257]

theorem exact788 : Primitive rule788 ∧
    Highway (fun i => orbit rule788 (186323+i)) 788 (2,-2) :=
  ⟨Completion.checked (by decide +kernel),
   (Block788.permanent rule788 (CheckPrefix.sound (by decide +kernel))).1⟩
#print axioms exact788

def rule844 := Lift.literal 292 [14, 30, 46, 62, 78, 93, 94, 95, 98, 100, 104, 105, 106, 107, 111, 112, 113, 115, 116, 119, 120, 122, 123, 132, 133, 135, 139, 140, 141, 146, 147, 149, 151, 156, 157, 159, 160, 166, 174, 175, 180, 184, 185, 187, 188, 190, 194, 195, 199, 200, 201, 202, 204, 205, 206, 208, 210, 211, 215, 217, 220, 222, 223, 229, 230, 231, 234, 240, 241, 242, 243, 245, 246, 247, 248, 249, 250, 251, 253, 254, 255, 257, 264, 265, 268, 269, 271, 274, 275, 276, 280, 281, 282, 283, 287, 288, 289]

theorem exact844 : Primitive rule844 ∧
    Highway (fun i => orbit rule844 (201811+i)) 844 (2,-2) :=
  ⟨Completion.checked (by decide +kernel),
   (Block844.permanent rule844 (CheckPrefix.sound (by decide +kernel))).1⟩
#print axioms exact844

def rule3912 := Lift.literal 298 [14, 30, 46, 62, 78, 93, 94, 95, 98, 100, 104, 105, 106, 107, 111, 112, 113, 115, 116, 119, 120, 122, 123, 132, 133, 135, 139, 140, 141, 146, 147, 149, 151, 156, 157, 159, 160, 166, 174, 175, 180, 184, 185, 187, 188, 190, 194, 195, 199, 200, 201, 202, 204, 205, 206, 208, 210, 211, 215, 217, 220, 222, 223, 229, 230, 231, 234, 240, 241, 242, 243, 245, 246, 247, 248, 249, 250, 251, 253, 254, 255, 257, 264, 265, 268, 269, 271, 276, 277, 280, 282, 286, 287, 288, 291, 292, 293, 294, 295, 297]

theorem exact3912 : Primitive rule3912 ∧
    Highway (fun i => orbit rule3912 (199198+i)) 3912 (-4,-4) :=
  ⟨Completion.checked (by decide +kernel),
   (Block3912.permanent rule3912 (CheckPrefix.sound (by decide +kernel))).1⟩
#print axioms exact3912
end Competing
