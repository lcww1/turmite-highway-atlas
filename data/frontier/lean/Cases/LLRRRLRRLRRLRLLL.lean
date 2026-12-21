import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLRRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨824,-1083,9,14⟩,0x3fdfffffffffffff7e3e1f87c1e07018,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.right,.left,.right,.left,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 4982986717
def period : Nat := 244

def a0 : Packed := ⟨(827,-1082),.east,0x2020202010000000003060707040000000003080d0c080000000002070c0d0c000001010103070c0000000104030100000000000104060000000000000102080a00000000000001050c000000000000000107000000000000000002000000000000000001000000⟩
def a64 : Packed := ⟨(827,-1074),.west,0x101010101010000000104030305030000000105070809050000000105090e0c080001010103070c0d0c000104030103070c00000104060301000000000102060800000000000001030a0b00000000000001060d000000000000000208000000000000000104000000000000000102000000⟩
def a128 : Packed := ⟨(829,-1074),.east,0x1010202010100000001040606040201000001040807060603000001020709090b0600000001060a0e0e0a0001010103070d0f0d000104030103080d00000104060301000000000102060800000000000001030a0b00000000000001060d000000000000000208000000000000000104000000000000000102000000⟩
def a192 : Packed := ⟨(829,-1080),.east,0x2020202010100000003060707040201000003070c0c080603000002050a0d0c0b0600000002060b0f0e0a0001010103080e0f0d000104030104090d00000104060402000000000102080a00000000000001050c0b00000000000001080e000000000000010409000000000000010204000000000000000102000000⟩
def a244 : Packed := ⟨(829,-1080),.east,0x2020202010100000003060707040201000003080d0c080603000002070c0d0c0b0601010103070c0f0e0a0104030104090e0f0d010406040204090d000102080a04020000000001050c0b00000000000001070e0b00000000000002090e000000000000010409000000000000010204000000000000000102000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a244 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a244 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a244 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRRLRRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLRRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLRRLRLLL.blank_if_entry
