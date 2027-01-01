import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLLRRRRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1323,-131,10,8⟩,0x301e0f83f8fffffff3fc,⟨[.left,.left,.left,.left,.left,.right,.left,.left,.right,.right,.right,.right,.right,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 11892787912
def period : Nat := 340

def a0 : Packed := ⟨(1324,-128),.south,0x3060000000000000000030a020000000000000001090700000000000000010b07040f0000000000050d0d0904050500000005050303000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1328,-126),.north,0x4070000000000000000040c0300000000000000020c0900000000000000020f0b061000000000000510120d07070903000005060605020203030000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(1330,-128),.north,0x5080000000000000001070e030000000000000107110a0000000000000006130b061000000000000813120d0707090300050d0a0705020203030005050101000000000000000000000000000000⟩
def a192 : Packed := ⟨(1330,-130),.north,0x5080000000000000001070e030000000000000107110a0000000000000208130b081200000000020c1514100908090300050f0f0c0a060303030005060504040400000000000101000000000000⟩
def a256 : Packed := ⟨(1332,-130),.north,0x5080000000000000002080e03000000000000020a130a000000000000050e160b081200000000061319161109080903000613130e0c070303030107080604050500000002020101000000000000⟩
def a320 : Packed := ⟨(1330,-128),.south,0x5080000000000000002090f03000000000003050b150b0000000000030910180c08120000000108151a161109080903010a16130e0c07030303050d0c0804050500000005050303000000000000⟩
def a340 : Packed := ⟨(1326,-130),.south,0x5080000000000000002090f03000000000003060c150b0000000000030a12190c08120000000109171b171209080903010b17140f0d08030303050d0d0904050500000005050303000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a340 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a340 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a340 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLLRRRRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLRRRRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLRRRRRLRL.blank_if_entry
