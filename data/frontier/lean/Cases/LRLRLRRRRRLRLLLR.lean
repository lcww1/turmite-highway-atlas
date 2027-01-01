import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLRRRRRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1999,3468,12,12⟩,0xfe0ff0ff0ff8ff8ff0ffcffcffe33f01f00f,⟨[.left,.right,.left,.right,.left,.right,.right,.right,.right,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 67410543400
def period : Nat := 232

def a0 : Packed := ⟨(2000,3468),.north,0x1000000000000000001010002030000000000000104040201030000000000010303040607000000000000010201030a0e0b050000000000000307090b0c0a000000000001050606090d000d00000001030000080a0a0f010c0000000000000006070b00030000000000000000090b0a03⟩
def a64 : Packed := ⟨(2004,3478),.north,0x102000000000000000001010003040000000000000104050403040000000000010303050909000000000000010201030b100d060000000000000307090e110c0000000000010506060a10030e00000001030000080a0a13060d0000000000000006080e040500000000000000000a0c0b04⟩
def a128 : Packed := ⟨(2008,3476),.south,0x10100000101000000000000020301000203000000000000000304020103040000000000000206070604040000000000010405080c0a000000000001030305080c100d06000000010201060a090e110c0000000000020606060a10030e00000001030000080a0a13060d0000000000000006080e040500000000000000000a0c0b04⟩
def a192 : Packed := ⟨(2004,3478),.south,0x10100000000000000010100010201000000000001040401000304000000000103030405040304040000000102010307090804040000000000030706080c0a000000000001050606080c100d06000001030303080a090e110c0000010201040806060a10030e00000002040000080a0a13060d0000000000000006080e040500000000000000000a0c0b04⟩
def a232 : Packed := ⟨(2002,3470),.north,0x1010000000000000001010002030100000000000104040201030400000000010303040607060504000000010201030a0e0b050400000000000307090b0c0a000000000001050606090d100d06000001030303080a0a0f110c0000010201040806070b10030e00000002040000090b0a13060d0000000000000007090e040500000000000000000a0c0b04⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a232 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a232 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a232 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLRRRRRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRRRRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLRRRRRLRLLLR.blank_if_entry
